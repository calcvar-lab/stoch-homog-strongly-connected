import StochHomog.CellRescale

/-!
# Lemma 3.14, Step 3: the `Lᵖ` estimates of the glued function

`‖∑ 𝟙_{A_i} F_i‖_{Lᵖ} ≤ C ‖G‖_{Lᵖ(D)}` when the `A_i` (resp. `B_i ⊆ D`) are pairwise disjoint and
`‖F_i‖_{Lᵖ(A_i)} ≤ C ‖G‖_{Lᵖ(B_i)}` (the computation at the end of Step 3 of the paper).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem apply_sum_indicator_of_disjoint {α ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    {A : ι → Set α} (hAd : (s : Set ι).PairwiseDisjoint A) (F : ι → α → E) (x : α)
    (g : E → ℝ≥0∞) (hg : g 0 = 0) :
    g (∑ i ∈ s, (A i).indicator (F i) x) = ∑ i ∈ s, (A i).indicator (fun y => g (F i y)) x := by
  classical
  by_cases h : ∃ i ∈ s, x ∈ A i
  · obtain ⟨i, hi, hx⟩ := h
    have hj : ∀ j ∈ s, j ≠ i → x ∉ A j := fun j hjs hji hxj =>
      Set.disjoint_left.1 (hAd hjs hi hji) hxj hx
    rw [Finset.sum_eq_single i (fun j hjs hji => indicator_of_notMem (hj j hjs hji) _)
        (fun h => absurd hi h),
      Finset.sum_eq_single i (fun j hjs hji => indicator_of_notMem (hj j hjs hji) _)
        (fun h => absurd hi h), indicator_of_mem hx, indicator_of_mem hx]
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => indicator_of_notMem (h j hj) _,
      Finset.sum_eq_zero fun j hj => indicator_of_notMem (h j hj) _, hg]

theorem lintegral_rpow_le_of_eLpNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {μ ν : Measure (Sp N)} {f : Sp N → E} {g : Sp N → F}
    {C : ℝ≥0∞} (h : eLpNorm f p μ ≤ C * eLpNorm g p ν) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ C ^ p.toReal * ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp] at h
  have h2 := ENNReal.rpow_le_rpow h hq.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h2

/-- **The `Lᵖ` estimate of Step 3.** -/
theorem eLpNorm_sum_indicator_le {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) {ι : Type*} (s : Finset ι) {A B : ι → Set (Sp N)}
    (hAm : ∀ i ∈ s, MeasurableSet (A i)) (hBm : ∀ i ∈ s, MeasurableSet (B i))
    (hAd : (s : Set ι).PairwiseDisjoint A) (hBd : (s : Set ι).PairwiseDisjoint B)
    {D : Set (Sp N)} (hBD : ∀ i ∈ s, B i ⊆ D) (F : ι → Sp N → E) (G : Sp N → E)
    (hF : ∀ i ∈ s, AEStronglyMeasurable (F i) (volume.restrict (A i))) (C : ℝ≥0)
    (hb : ∀ i ∈ s, eLpNorm (F i) p (volume.restrict (A i)) ≤
      C * eLpNorm G p (volume.restrict (B i))) :
    eLpNorm (∑ i ∈ s, (A i).indicator (F i)) p volume ≤
      C * eLpNorm G p (volume.restrict D) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set q := p.toReal
  have hpt : ∀ x, ‖(∑ i ∈ s, (A i).indicator (F i)) x‖ₑ ^ q =
      ∑ i ∈ s, (A i).indicator (fun y => ‖F i y‖ₑ ^ q) x := by
    intro x
    rw [Finset.sum_apply]
    exact apply_sum_indicator_of_disjoint s hAd F x (fun e => ‖e‖ₑ ^ q)
      (by simp [ENNReal.zero_rpow_of_pos hq])
  have hint : ∫⁻ x, ‖(∑ i ∈ s, (A i).indicator (F i)) x‖ₑ ^ q =
      ∑ i ∈ s, ∫⁻ x in A i, ‖F i x‖ₑ ^ q := by
    simp_rw [hpt]
    rw [lintegral_finset_sum' _ fun i hi =>
      (aemeasurable_indicator_iff (hAm i hi)).2 ((hF i hi).enorm.pow_const q)]
    exact Finset.sum_congr rfl fun i hi => lintegral_indicator (hAm i hi) _
  have hle : ∫⁻ x, ‖(∑ i ∈ s, (A i).indicator (F i)) x‖ₑ ^ q ≤
      (C : ℝ≥0∞) ^ q * ∫⁻ x in D, ‖G x‖ₑ ^ q := by
    rw [hint]
    calc ∑ i ∈ s, ∫⁻ x in A i, ‖F i x‖ₑ ^ q
        ≤ ∑ i ∈ s, (C : ℝ≥0∞) ^ q * ∫⁻ x in B i, ‖G x‖ₑ ^ q :=
          Finset.sum_le_sum fun i hi => lintegral_rpow_le_of_eLpNorm_le hp0 hp (hb i hi)
      _ = (C : ℝ≥0∞) ^ q * ∫⁻ x in ⋃ i ∈ s, B i, ‖G x‖ₑ ^ q := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset hBd hBm]
      _ ≤ _ := by
          exact mul_le_mul_right (lintegral_mono_set (iUnion₂_subset hBD)) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  calc (∫⁻ x, ‖(∑ i ∈ s, (A i).indicator (F i)) x‖ₑ ^ q) ^ (1 / q)
      ≤ ((C : ℝ≥0∞) ^ q * ∫⁻ x in D, ‖G x‖ₑ ^ q) ^ (1 / q) := by gcongr
    _ = C * (∫⁻ x in D, ‖G x‖ₑ ^ q) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]

theorem aestronglyMeasurable_sum_indicator {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    (s : Finset ι) {A : ι → Set (Sp N)} (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (F : ι → Sp N → E) (hF : ∀ i ∈ s, AEStronglyMeasurable (F i) (volume.restrict (A i)))
    (μ : Measure (Sp N)) (hμ : μ ≤ volume) :
    AEStronglyMeasurable (∑ i ∈ s, (A i).indicator (F i)) μ :=
  Finset.aestronglyMeasurable_sum _ fun i hi =>
    ((aestronglyMeasurable_indicator_iff (hAm i hi)).2 (hF i hi)).mono_measure hμ

end StochHomog
