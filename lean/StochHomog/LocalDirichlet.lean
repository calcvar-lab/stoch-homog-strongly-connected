import StochHomog.Prop31
import Homogenization.Subadditive
import Homogenization.Step4

/-!
# The local Dirichlet problems of the proof of Proposition 3.2 (Step 1)

For a fixed realization `ω` and `u ∈ W^{1,p}(O;ℝᵐ)`:
* `mloc p W S u A = m^{ω,ε}_u(A) = inf { ∫_A W(x,∇v)𝟙_S : v - u ∈ W^{1,p}_0(A;ℝᵐ) }`, with
  `W = W_ε(ω,·,·)` and `S = O_ε(ω)`, eq. (4.23); the competitors are written `v = u + φ`,
  `φ ∈ W^{1,p}_0(A;ℝᵐ)`, so that `∇v = ∇u + ∇φ` on `A`;
* `mbar p W Oe u A = m̄^ω_u(A) = limsup_{ε→0} m^{ω,ε}_u(A)`, eq. (4.22).

We prove the two properties used in Step 3 (subadditivity and the bound
`m̄^ω_u(A) ≤ ∫_A β(1+|∇u|ᵖ)`), and Remark 4.2: for the affine function `u_{x₀}`,
`m^{ω,ε}_{u_{x₀}}(Q_ρ(x₀))/|Q_ρ(x₀)| = 𝓗^ρ[W_ε;O_ε](x₀,∇u(x₀))`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `m^{ω,ε}_u(A)`, eq. (4.23). -/
noncomputable def mloc {p : ℝ≥0∞} {O : Set (Sp N)} (W : Sp N → Mat m N → ℝ≥0∞) (S : Set (Sp N))
    (u : W1p N m p O) (A : Set (Sp N)) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1p0ae p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
    ∫⁻ y in A, S.indicator (fun y => W y (u.grad y + φ.2 y)) y

/-- `m̄^ω_u(A) = limsup_{ε→0} m^{ω,ε}_u(A)`, eq. (4.22). -/
noncomputable def mbar {p : ℝ≥0∞} {O : Set (Sp N)} (W : ℝ → Sp N → Mat m N → ℝ≥0∞)
    (Oe : ℝ → Set (Sp N)) (u : W1p N m p O) (A : Set (Sp N)) : ℝ≥0∞ :=
  limsup (fun ε => mloc (W ε) (Oe ε) u A) (𝓝[>] 0)

/-! ### `W^{1,p}_0` -/

theorem hasWeakGrad_zero (U : Set (Sp N)) :
    HasWeakGrad U (fun _ => (0 : Tgt m)) (fun _ => (0 : Mat m N)) := by
  intro ψ _ _ _ v
  simp

theorem zero_mem_W1p0ae (p : ℝ≥0∞) (A : Set (Sp N)) :
    ((fun _ => (0 : Tgt m)), (fun _ => (0 : Mat m N))) ∈
      (W1p0ae p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))) :=
  ⟨Eventually.of_forall fun _ _ => rfl,
    (MemLp.zero' : MemLp (fun _ : Sp N => (0 : Tgt m)) p volume),
    ⟨aestronglyMeasurable_const, by
      show eLpNorm (fun _ : Sp N => (0 : Mat m N)) p volume < ⊤
      calc eLpNorm (fun _ : Sp N => (0 : Mat m N)) p volume
          ≤ eLpNorm (fun _ : Sp N => (0 : ℝ)) p volume := eLpNorm_mono fun x => by simp
        _ = 0 := eLpNorm_zero'
        _ < ⊤ := ENNReal.zero_lt_top⟩, hasWeakGrad_zero _⟩

/-- The sum of `φ ∈ W^{1,p}_0(B)` and `ψ ∈ W^{1,p}_0(C)` lies in `W^{1,p}_0(A)` for `B, C ⊆ A`. -/
theorem W1p0ae.add {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B C : Set (Sp N)}
    {φ ψ : (Sp N → Tgt m) × (Sp N → Mat m N)} (hBA : B ⊆ A) (hCA : C ⊆ A)
    (hφ : φ ∈ W1p0ae p B) (hψ : ψ ∈ W1p0ae p C) :
    (φ.1 + ψ.1, φ.2 + ψ.2) ∈ W1p0ae p A := by
  refine ⟨?_, memLp_add' hφ.2.1 hψ.2.1, memLp_add' hφ.2.2.1 hψ.2.2.1,
    HasWeakGrad.add_univ hφ.2.1 hφ.2.2.1 hψ.2.1 hψ.2.2.1 hφ.2.2.2 hψ.2.2.2⟩
  filter_upwards [hφ.1, hψ.1] with y h1 h2 hy
  simp [h1 fun h => hy (hBA h), h2 fun h => hy (hCA h)]

/-- `φ ∈ W^{1,p}_0(V)` has zero gradient a.e. on every open `U` disjoint from `V`. -/
theorem W1p0ae.grad_ae_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V : Set (Sp N)} (hUo : IsOpen U)
    (hUV : Disjoint U V) {φ : (Sp N → Tgt m) × (Sp N → Mat m N)} (hφ : φ ∈ W1p0ae p V) :
    φ.2 =ᵐ[volume.restrict U] 0 := by
  have h0 : φ.1 =ᵐ[volume.restrict U] 0 := by
    rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    filter_upwards [hφ.1] with y hy hyU
    exact hy (Set.disjoint_left.1 hUV hyU)
  have := HasWeakGrad.eq_zero_on_open hUo h0 hφ.2.2.1 hφ.2.2.2
  rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet]
  exact this

/-! ### Properties of `m^{ω,ε}_u` and `m̄^ω_u` -/

section

variable {p : ℝ≥0∞} {O : Set (Sp N)}

/-- `m^{ω,ε}_u(A) ≤ ∫_A W(x,∇u)𝟙_S` (`u` is admissible). -/
theorem mloc_le_self (W : Sp N → Mat m N → ℝ≥0∞) (S : Set (Sp N)) (u : W1p N m p O)
    (A : Set (Sp N)) :
    mloc W S u A ≤ ∫⁻ y in A, S.indicator (fun y => W y (u.grad y)) y := by
  refine (iInf₂_le _ (zero_mem_W1p0ae p A)).trans (le_of_eq ?_)
  simp

/-- By (C₄), `m^{ω,ε}_u(A) ≤ ∫_A β(1+|∇u|ᵖ)`. -/
theorem mloc_le_growth {W : Sp N → Mat m N → ℝ≥0∞} {β : ℝ}
    (hC4 : ∀ x ξ, W x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (S : Set (Sp N))
    (u : W1p N m p O) (A : Set (Sp N)) :
    mloc W S u A ≤ ∫⁻ y in A, ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal) :=
  (mloc_le_self W S u A).trans (lintegral_mono fun y =>
    (indicator_le_self _ _ y).trans (hC4 y _))

/-- **Subadditivity of `m^{ω,ε}_u`** (Step 3): for disjoint open `U, V ⊆ A` with
`𝓛ᴺ(A ∖ (U ∪ V)) = 0`, `m^{ω,ε}_u(A) ≤ m^{ω,ε}_u(U) + m^{ω,ε}_u(V)`. -/
theorem mloc_subadd [Fact (1 ≤ p)] (W : Sp N → Mat m N → ℝ≥0∞) (S : Set (Sp N))
    (u : W1p N m p O) {A U V : Set (Sp N)} (hUo : IsOpen U) (hVo : IsOpen V)
    (hUV : Disjoint U V) (hUVA : U ∪ V ⊆ A) (hnull : volume (A \ (U ∪ V)) = 0) :
    mloc W S u A ≤ mloc W S u U + mloc W S u V := by
  have key : ∀ φ ∈ (W1p0ae p U : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
      ∀ ψ ∈ (W1p0ae p V : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
      mloc W S u A ≤ (∫⁻ y in U, S.indicator (fun y => W y (u.grad y + φ.2 y)) y) +
        ∫⁻ y in V, S.indicator (fun y => W y (u.grad y + ψ.2 y)) y := by
    intro φ hφ ψ hψ
    have hsum := W1p0ae.add (subset_union_left.trans hUVA) (subset_union_right.trans hUVA) hφ hψ
    refine (iInf₂_le _ hsum).trans (le_of_eq ?_)
    have hAeq : A =ᵐ[volume] (U ∪ V : Set (Sp N)) := by
      refine (ae_eq_set.2 ⟨?_, ?_⟩)
      · exact hnull
      · rw [sdiff_eq_empty.2 hUVA, measure_empty]
    rw [setLIntegral_congr hAeq, lintegral_union hVo.measurableSet hUV]
    have hψU := W1p0ae.grad_ae_zero hUo hUV hψ
    have hφV := W1p0ae.grad_ae_zero hVo hUV.symm hφ
    congr 1
    · refine lintegral_congr_ae ?_
      filter_upwards [hψU] with y hy
      simp only [Pi.zero_apply] at hy
      by_cases hyS : y ∈ S <;> simp [hyS, hy]
    · refine lintegral_congr_ae ?_
      filter_upwards [hφV] with y hy
      simp only [Pi.zero_apply] at hy
      by_cases hyS : y ∈ S <;> simp [hyS, hy]
  calc mloc W S u A
      ≤ ⨅ φ ∈ (W1p0ae p U : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
          ⨅ ψ ∈ (W1p0ae p V : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
          ((∫⁻ y in U, S.indicator (fun y => W y (u.grad y + φ.2 y)) y) +
            ∫⁻ y in V, S.indicator (fun y => W y (u.grad y + ψ.2 y)) y) :=
        le_iInf₂ fun φ hφ => le_iInf₂ fun ψ hψ => key φ hφ ψ hψ
    _ = mloc W S u U + mloc W S u V := by
        symm
        unfold mloc
        rw [ENNReal.iInf_add]; refine iInf_congr fun φ => ?_
        rw [ENNReal.iInf_add]; refine iInf_congr fun _ => ?_
        rw [ENNReal.add_iInf]; refine iInf_congr fun ψ => ?_
        rw [ENNReal.add_iInf]

/-- **Subadditivity of `m̄^ω_u`** (Step 3). -/
theorem mbar_subadd [Fact (1 ≤ p)] (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (Oe : ℝ → Set (Sp N))
    (u : W1p N m p O) {A U V : Set (Sp N)} (hUo : IsOpen U) (hVo : IsOpen V)
    (hUV : Disjoint U V) (hUVA : U ∪ V ⊆ A) (hnull : volume (A \ (U ∪ V)) = 0) :
    mbar W Oe u A ≤ mbar W Oe u U + mbar W Oe u V :=
  (limsup_le_limsup (Eventually.of_forall fun ε =>
    mloc_subadd (W ε) (Oe ε) u hUo hVo hUV hUVA hnull) (by isBoundedDefault)
    (by isBoundedDefault)).trans (ennreal_limsup_add_le _ _)

/-- `m̄^ω_u(A) ≤ ∫_A β(1+|∇u|ᵖ)` (Step 3, the measure `ν_u`). -/
theorem mbar_le_growth {W : ℝ → Sp N → Mat m N → ℝ≥0∞} {β : ℝ}
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (Oe : ℝ → Set (Sp N))
    (u : W1p N m p O) (A : Set (Sp N)) :
    mbar W Oe u A ≤ ∫⁻ y in A, ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal) :=
  limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ε =>
    mloc_le_growth (hC4 ε) (Oe ε) u A)

end

/-! ### Remark 4.2: the affine case -/

/-- The affine function `u_{x₀}(x) = a + ξ₀(x - x₀)` as an element of `W^{1,p}(O;ℝᵐ)`. -/
noncomputable def W1p.affine {p : ℝ≥0∞} {O : Set (Sp N)} (hOb : Bornology.IsBounded O)
    (a : Tgt m) (ξ₀ : Mat m N) (x₀ : Sp N) : W1p N m p O where
  toFun := affX a ξ₀ x₀
  grad := fun _ => ξ₀
  memLp := memLp_affineMap hOb a ξ₀ x₀ p
  memLp_grad := by
    have : IsFiniteMeasure (volume.restrict O) :=
      isFiniteMeasure_restrict.2 hOb.measure_lt_top.ne
    exact memLp_const ξ₀
  weak := hasWeakGrad_affineMap O a ξ₀ x₀

/-- **Remark 4.2**: `m^{ω,ε}_{u_{x₀}}(Q_ρ(x₀))/|Q_ρ(x₀)| = 𝓗^ρ[W_ε;O_ε](x₀,∇u(x₀))`. -/
theorem mloc_affine_div {p : ℝ≥0∞} {O : Set (Sp N)} (hOb : Bornology.IsBounded O)
    (W : Sp N → Mat m N → ℝ≥0∞) (S : Set (Sp N)) (a : Tgt m) (ξ₀ : Mat m N) (x₀ : Sp N)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (cube ρ x₀))⁻¹ * mloc W S (W1p.affine (p := p) (O := O) hOb a ξ₀ x₀) (cube ρ x₀) =
      Hrho p W S ρ x₀ ξ₀ := by
  have hV : (volume (cube ρ x₀))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_pos hρ x₀).ne'
  have hV0 : (volume (cube ρ x₀))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (volume_cube_ne_top ρ x₀)
  unfold mloc Hrho
  rw [ENNReal.mul_iInf_of_ne hV0 hV]
  refine iInf_congr fun φ => ?_
  rw [ENNReal.mul_iInf_of_ne hV0 hV]
  rfl

end StochHomog
