import StochHomog.CellOperator

/-!
# Lemma 3.14, Step 2: rescaling

An extension operator `W^{1,p}(V) → W^{1,p}(U)` with constant `C` is transported by an affine map
`A(y) = s y + b` (`s > 0`) to an extension operator `W^{1,p}(A⁻¹V) → W^{1,p}(A⁻¹U)` with the same
constant (the factors `s^{N/p}` and `s^{N/p - 1}` cancel, `Proof-Lemma-Cell-Extension-Eq2`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- Transport of `W^{1,p}(U)` along an equality of sets. -/
def W1p.cast {p : ℝ≥0∞} {U V : Set (Sp N)} (h : U = V) (u : W1p N m p U) : W1p N m p V where
  toFun := u.toFun
  grad := u.grad
  memLp := h ▸ u.memLp
  memLp_grad := h ▸ u.memLp_grad
  weak := h ▸ u.weak

theorem affine_factor_mul {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) :
    ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) * ENNReal.ofReal |((s⁻¹) ^ N)⁻¹| ^ (1 / p.toReal)
      = 1 := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
    ← abs_mul, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), abs_one,
    ENNReal.ofReal_one, ENNReal.one_rpow]

theorem eLpNorm_smul_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    (s : ℝ) (F : Sp N → E) (μ : Measure (Sp N)) :
    eLpNorm (fun y => s • F y) p μ = ‖s‖ₑ * eLpNorm F p μ := by
  have h1 : eLpNorm (fun y => s • F y) p μ = eLpNorm (s • fun y => ‖F y‖) p μ :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun y => by simp [norm_smul])
  rw [h1, eLpNorm_const_smul, eLpNorm_norm]

/-- **Lemma 3.14, Step 2** (rescaling). -/
theorem IsExtension.rescale {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {U V : Set (Sp N)}
    (hU : IsOpen U) (hV : IsOpen V) {C : ℝ≥0} {P : W1p N m p V → W1p N m p U}
    (hP : IsExtension C P) {s : ℝ} (hs : 0 < s) (b : Sp N) :
    ∃ P' : W1p N m p ((fun y => s • y + b) ⁻¹' V) → W1p N m p ((fun y => s • y + b) ⁻¹' U),
      IsExtension C P' := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  set b' : Sp N := -(s⁻¹ • b)
  have hAA' : ∀ y : Sp N, s • (s⁻¹ • y + b') + b = y := fun y => by
    simp only [b', smul_add, smul_neg, smul_inv_smul₀ hs.ne']; abel
  have hA'A : ∀ y : Sp N, s⁻¹ • (s • y + b) + b' = y := fun y => by
    simp only [b', smul_add, inv_smul_smul₀ hs.ne']; abel
  have hVeq : (fun y => s⁻¹ • y + b') ⁻¹' ((fun y => s • y + b) ⁻¹' V) = V := by
    ext y; simp only [mem_preimage, hAA']
  have hcont : Continuous fun y : Sp N => s • y + b := by fun_prop
  have hAV : IsOpen ((fun y : Sp N => s • y + b) ⁻¹' V) := hV.preimage hcont
  -- the pulled-back function `w = v ∘ A⁻¹` on `V`
  let w : W1p N m p ((fun y => s • y + b) ⁻¹' V) → W1p N m p V := fun v =>
    W1p.cast hVeq (W1p.compAffine hp hAV v hs' b')
  refine ⟨fun v => W1p.compAffine hp hU (P (w v)) hs b, ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩⟩
  · have hq := (quasiMeasurePreserving_affine hs.ne' b).restrict
      (mapsTo_preimage (fun y : Sp N => s • y + b) V)
    have h1 := ae_eq_comp' hq.aemeasurable (hP.eq_on (w v)) hq.absolutelyContinuous
    refine h1.mono fun y hy => ?_
    change (P (w v)).toFun (s • y + b) = v.toFun y
    have hy' : (P (w v)).toFun (s • y + b) = (w v).toFun (s • y + b) := hy
    rw [hy']
    change v.toFun (s⁻¹ • (s • y + b) + b') = v.toFun y
    rw [hA'A]
  · change eLpNorm (fun y => (P (w v)).toFun (s • y + b)) p _ ≤ _
    rw [eLpNorm_comp_affine hp0 hp _ hs b hU.measurableSet]
    have hw : eLpNorm (w v).toFun p (volume.restrict V) =
        ENNReal.ofReal |((s⁻¹) ^ N)⁻¹| ^ (1 / p.toReal) *
          eLpNorm v.toFun p (volume.restrict ((fun y => s • y + b) ⁻¹' V)) := by
      change eLpNorm (fun y => v.toFun (s⁻¹ • y + b')) p (volume.restrict V) = _
      have := eLpNorm_comp_affine hp0 hp v.toFun hs' b' hAV.measurableSet
      rwa [hVeq] at this
    calc ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) * eLpNorm (P (w v)).toFun p (volume.restrict U)
        ≤ ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) *
            (C * eLpNorm (w v).toFun p (volume.restrict V)) := by gcongr; exact hP.bound _
      _ = C * eLpNorm v.toFun p (volume.restrict ((fun y => s • y + b) ⁻¹' V)) := by
          rw [hw, ← mul_assoc, mul_comm _ (C : ℝ≥0∞), mul_assoc, ← mul_assoc
            (ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal)), affine_factor_mul hs, one_mul]
  · change eLpNorm (fun y => s • (P (w v)).grad (s • y + b)) p _ ≤ _
    rw [eLpNorm_smul_fun s (fun y => (P (w v)).grad (s • y + b)), eLpNorm_comp_affine hp0 hp _ hs b hU.measurableSet]
    have hw : eLpNorm (w v).grad p (volume.restrict V) =
        ‖s⁻¹‖ₑ * (ENNReal.ofReal |((s⁻¹) ^ N)⁻¹| ^ (1 / p.toReal) *
          eLpNorm v.grad p (volume.restrict ((fun y => s • y + b) ⁻¹' V))) := by
      change eLpNorm (fun y => s⁻¹ • v.grad (s⁻¹ • y + b')) p (volume.restrict V) = _
      rw [eLpNorm_smul_fun s⁻¹ (fun y => v.grad (s⁻¹ • y + b'))]
      congr 1
      have := eLpNorm_comp_affine hp0 hp v.grad hs' b' hAV.measurableSet
      rwa [hVeq] at this
    have hss : ‖s‖ₑ * ‖s⁻¹‖ₑ = 1 := by
      rw [← enorm_mul, mul_inv_cancel₀ hs.ne', enorm_one]
    calc ‖s‖ₑ * (ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) *
          eLpNorm (P (w v)).grad p (volume.restrict U))
        ≤ ‖s‖ₑ * (ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) *
            (C * eLpNorm (w v).grad p (volume.restrict V))) := by
          gcongr; exact hP.bound_grad _
      _ = (‖s‖ₑ * ‖s⁻¹‖ₑ) * (ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) *
            ENNReal.ofReal |((s⁻¹) ^ N)⁻¹| ^ (1 / p.toReal)) *
            (C * eLpNorm v.grad p (volume.restrict ((fun y => s • y + b) ⁻¹' V))) := by
          rw [hw]; ring
      _ = _ := by rw [hss, affine_factor_mul hs, one_mul, one_mul]

end StochHomog
