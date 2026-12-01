import StochHomog.Minimization
import StochHomog.PoincareOne

/-!
# Auxiliary results for Proposition 2.11

* an elementary coercivity inequality (used instead of Young's inequality);
* the addition of a constant to an element of `W^{1,p}(S;ℝᵐ)` and its mean value;
* the estimate `|⨍_S w| 𝓛ᴺ(S)^{1/p} ≤ ‖w‖_{Lᵖ(S)}`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `K tᵖ - A t ≥ K/2 tᵖ - A (2A/K)^{1/(p-1)}` for `t ≥ 0` (replaces Young's inequality in Step 2
of the proof of Proposition 2.11). -/
theorem coercive_bound {K A p : ℝ} (hK : 0 < K) (hA : 0 ≤ A) (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) :
    K / 2 * t ^ p - A * (2 * A / K) ^ (1 / (p - 1)) ≤ K * t ^ p - A * t := by
  set T := (2 * A / K) ^ (1 / (p - 1)) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg ht _
  by_cases htT : t ≤ T
  · have : A * t ≤ A * T := mul_le_mul_of_nonneg_left htT hA
    nlinarith
  · push Not at htT
    have ht0 : 0 < t := lt_of_le_of_lt hT0 htT
    have hp1 : 0 < p - 1 := by linarith
    have hTp : T ^ (p - 1) = 2 * A / K := by
      rw [hT, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
    have hle : 2 * A / K ≤ t ^ (p - 1) := hTp ▸ Real.rpow_le_rpow hT0 htT.le hp1.le
    have hsplit : t ^ p = t ^ (p - 1) * t := by
      rw [Real.rpow_sub_one ht0.ne']; field_simp
    have hAt : A * t ≤ K / 2 * t ^ p := by
      rw [hsplit]
      have : A ≤ K / 2 * t ^ (p - 1) := by
        rw [div_le_iff₀ hK] at hle; linarith
      nlinarith
    have : 0 ≤ A * T := mul_nonneg hA hT0
    nlinarith

/-- `u + c ∈ W^{1,p}(S;ℝᵐ)` for `u ∈ W^{1,p}(S;ℝᵐ)` and a constant `c ∈ ℝᵐ`. -/
noncomputable def W1p.addConst {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set (Sp N)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p N m p S) (c : Tgt m) : W1p N m p S :=
  u.addLip hSo hSb (fun _ => c) (LipschitzWith.const c)

@[simp] theorem W1p.addConst_toFun {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set (Sp N)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p N m p S) (c : Tgt m) :
    (W1p.addConst hSo hSb u c).toFun = u.toFun + fun _ => c := rfl

@[simp] theorem W1p.addConst_grad {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set (Sp N)} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S) (u : W1p N m p S) (c : Tgt m) :
    (W1p.addConst hSo hSb u c).grad = u.grad := by
  change u.grad + fderiv ℝ (fun _ : Sp N => c) = u.grad
  funext y; simp

theorem integrable_apply {S : Set (Sp N)} {u : Sp N → Tgt m}
    (hu : Integrable u (volume.restrict S)) (j : Fin m) :
    Integrable (fun x => u x j) (volume.restrict S) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).integrable_comp hu

/-- `⨍_S (u + c) = ⨍_S u + c`. -/
theorem meanOn_add_const {S : Set (Sp N)} (hS0 : volume S ≠ 0) (hSt : volume S ≠ ⊤)
    {u : Sp N → Tgt m} (hu : Integrable u (volume.restrict S)) (c : Tgt m) :
    meanOn S (u + fun _ => c) = meanOn S u + c := by
  funext j
  have hv : (volume S).toReal ≠ 0 := (ENNReal.toReal_pos hS0 hSt).ne'
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSt.lt_top⟩
  simp only [meanOn, Pi.add_apply]
  rw [integral_add (integrable_apply hu j) (integrable_const _), setIntegral_const,
    smul_eq_mul, measureReal_def, mul_add, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

/-- `|⨍_S w| 𝓛ᴺ(S)^{1/p} ≤ ‖w‖_{Lᵖ(S)}` (Hölder's inequality). -/
theorem enorm_meanOn_mul_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {S : Set (Sp N)}
    (hS0 : volume S ≠ 0) (hSt : volume S ≠ ⊤) {w : Sp N → Tgt m}
    (hw : AEStronglyMeasurable w (volume.restrict S)) :
    ‖meanOn S w‖ₑ * volume S ^ (1 / p.toReal) ≤ eLpNorm w p (volume.restrict S) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le one_pos hp1).ne' hp
  have hV : 0 < (volume S).toReal := ENNReal.toReal_pos hS0 hSt
  -- `‖w‖_{L¹(S)} ≤ ‖w‖_{Lᵖ(S)} 𝓛ᴺ(S)^{1 - 1/p}`
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp1 hw
  rw [Measure.restrict_apply_univ] at hH
  simp only [ENNReal.toReal_one, div_one] at hH
  -- `|⨍_S w_j| ≤ 𝓛ᴺ(S)⁻¹ ‖w‖_{L¹(S)}`
  have hj : ∀ j, ‖meanOn S w j‖ₑ ≤ (volume S)⁻¹ * eLpNorm w 1 (volume.restrict S) := by
    intro j
    simp only [meanOn]
    rw [enorm_mul, eLpNorm_one_eq_lintegral_enorm]
    have h1 : ‖((volume S).toReal)⁻¹‖ₑ = (volume S)⁻¹ := by
      rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos hV,
        ENNReal.ofReal_toReal hSt]
    rw [h1]
    gcongr
    calc ‖∫ x in S, w x j‖ₑ ≤ ∫⁻ x in S, ‖w x j‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x in S, ‖w x‖ₑ := lintegral_mono fun x => enorm_apply_le j
  have hmean : ‖meanOn S w‖ₑ ≤ (volume S)⁻¹ * eLpNorm w 1 (volume.restrict S) :=
    enorm_le_of_forall hj
  calc ‖meanOn S w‖ₑ * volume S ^ (1 / p.toReal)
      ≤ (volume S)⁻¹ * eLpNorm w 1 (volume.restrict S) * volume S ^ (1 / p.toReal) := by
        gcongr
    _ ≤ (volume S)⁻¹ * (eLpNorm w p (volume.restrict S) * volume S ^ (1 - 1 / p.toReal)) *
          volume S ^ (1 / p.toReal) := by gcongr
    _ = eLpNorm w p (volume.restrict S) *
          ((volume S)⁻¹ * (volume S ^ (1 - 1 / p.toReal) * volume S ^ (1 / p.toReal))) := by
        ring
    _ = eLpNorm w p (volume.restrict S) := by
        rw [← ENNReal.rpow_add _ _ hS0 hSt, sub_add_cancel, ENNReal.rpow_one,
          ENNReal.inv_mul_cancel hS0 hSt, mul_one]

/-- **Cited result: the Poincaré–Wirtinger inequality** on `O`, with constant `C₁`:
`‖v - ⨍_O v‖_{Lᵖ(O)} ≤ C₁ ‖∇v‖_{Lᵖ(O)}` for `v ∈ W^{1,p}(O;ℝᵐ)`. -/
def CitedPoincareWirtinger (p : ℝ≥0∞) (O : Set (Sp N)) (C₁ : ℝ≥0) : Prop :=
  ∀ v : W1p N m p O, eLpNorm (v.toFun - fun _ => meanOn O v.toFun) p (volume.restrict O) ≤
    C₁ * eLpNorm v.grad p (volume.restrict O)

/-- **Step 2 of the proof of Proposition 2.11**, eq. (2.26): if `P_ε` is an extension operator
with constant `C` and `u ∈ W^{1,p}(O_ε;ℝᵐ)` has mean value `κ` on `O_ε`, then
`‖u‖_{Lᵖ(O_ε)} ≤ 2 C₁ C ‖∇u‖_{Lᵖ(O_ε)} + |κ| 𝓛ᴺ(O)^{1/p}`. -/
theorem coercive_estimate {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)}
    (hOb : Bornology.IsBounded O) {C₁ : ℝ≥0} (hPW : CitedPoincareWirtinger (m := m) p O C₁)
    {S : Set (Sp N)} (hSo : IsOpen S) (hSO : S ⊆ O) (hS0 : volume S ≠ 0)
    {C : ℝ≥0} {P : W1p N m p S → W1p N m p O} (hext : IsExtension C P)
    {κ : Tgt m} (u : W1p N m p S) (hu : meanOn S u.toFun = κ) :
    eLpNorm u.toFun p (volume.restrict S) ≤
      2 * C₁ * C * eLpNorm u.grad p (volume.restrict S) + ‖κ‖ₑ * volume O ^ (1 / p.toReal) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hSb : Bornology.IsBounded S := hOb.subset hSO
  have hSt : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSt.lt_top⟩
  have huint : Integrable u.toFun (volume.restrict S) := u.memLp.integrable hp1
  set a := eLpNorm u.grad p (volume.restrict S)
  -- `v̂ = P(u - κ)` and `c = ⨍_O v̂`
  set v := W1p.addConst hSo hSb u (-κ)
  set vh := P v
  set c := meanOn O vh.toFun
  set w : Sp N → Tgt m := u.toFun + fun _ => -κ - c
  have hconst : ∀ d : Tgt m, eLpNorm (fun _ : Sp N => d) p (volume.restrict S) =
      ‖d‖ₑ * volume S ^ (1 / p.toReal) := by
    intro d
    rw [eLpNorm_const' d hp0 hp, Measure.restrict_apply_univ]
  -- (1) `‖w‖_{Lᵖ(O_ε)} ≤ C₁ C ‖∇u‖_{Lᵖ(O_ε)}`, by Poincaré–Wirtinger on `O`
  have h1 : eLpNorm w p (volume.restrict S) ≤ C₁ * C * a := by
    have hae : w =ᵐ[volume.restrict S] vh.toFun - fun _ => c := by
      filter_upwards [hext.eq_on v] with x hx
      show u.toFun x + (-κ - c) = vh.toFun x - c
      rw [show vh.toFun x = v.toFun x from hx]
      simp only [v, W1p.addConst_toFun, Pi.add_apply]
      abel
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm (vh.toFun - fun _ => c) p (volume.restrict S)
        ≤ eLpNorm (vh.toFun - fun _ => c) p (volume.restrict O) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hSO le_rfl)
      _ ≤ C₁ * eLpNorm vh.grad p (volume.restrict O) := hPW vh
      _ ≤ C₁ * (C * eLpNorm v.grad p (volume.restrict S)) := by gcongr; exact hext.bound_grad v
      _ = C₁ * C * a := by simp only [v, W1p.addConst_grad, a]; ring
  -- (2) `|c| 𝓛ᴺ(O_ε)^{1/p} ≤ ‖w‖_{Lᵖ(O_ε)}`, since `⨍_{O_ε} w = -c`
  have h2 : ‖c‖ₑ * volume S ^ (1 / p.toReal) ≤ eLpNorm w p (volume.restrict S) := by
    have hmean : meanOn S w = -c := by
      rw [meanOn_add_const hS0 hSt huint, hu]; abel
    have := enorm_meanOn_mul_le hp1 hp hS0 hSt (w := w)
      (u.memLp.1.add aestronglyMeasurable_const)
    rwa [hmean, enorm_neg] at this
  -- (3) `u = w + c + κ`
  have hu_eq : u.toFun = (w + fun _ => c) + fun _ => κ := by
    funext x; simp only [w, Pi.add_apply]; abel
  have hmeasw : AEStronglyMeasurable w (volume.restrict S) :=
    u.memLp.1.add aestronglyMeasurable_const
  have hvol : volume S ^ (1 / p.toReal) ≤ volume O ^ (1 / p.toReal) :=
    ENNReal.rpow_le_rpow (measure_mono hSO) (by positivity)
  calc eLpNorm u.toFun p (volume.restrict S)
      = eLpNorm ((w + fun _ => c) + fun _ => κ) p (volume.restrict S) := by rw [← hu_eq]
    _ ≤ eLpNorm (w + fun _ => c) p (volume.restrict S) +
          eLpNorm (fun _ : Sp N => κ) p (volume.restrict S) :=
        eLpNorm_add_le (hmeasw.add aestronglyMeasurable_const) aestronglyMeasurable_const hp1
    _ ≤ (eLpNorm w p (volume.restrict S) + eLpNorm (fun _ : Sp N => c) p (volume.restrict S)) +
          eLpNorm (fun _ : Sp N => κ) p (volume.restrict S) := by
        gcongr; exact eLpNorm_add_le hmeasw aestronglyMeasurable_const hp1
    _ ≤ (eLpNorm w p (volume.restrict S) + eLpNorm w p (volume.restrict S)) +
          ‖κ‖ₑ * volume O ^ (1 / p.toReal) := by
        rw [hconst c, hconst κ]
        gcongr ?_ + ?_
        · exact add_le_add le_rfl h2
        · gcongr
    _ ≤ (C₁ * C * a + C₁ * C * a) + ‖κ‖ₑ * volume O ^ (1 / p.toReal) := by
        gcongr
    _ = 2 * C₁ * C * a + ‖κ‖ₑ * volume O ^ (1 / p.toReal) := by ring

end StochHomog
