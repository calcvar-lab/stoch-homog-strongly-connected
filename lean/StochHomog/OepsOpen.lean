import StochHomog.RandomPerforation

/-!
# `O_ε(ω)` is open (Remark 3.10)

For every `ε` (and every `ω`), `O_ε(ω)` is open: for `ε ≠ 0` the holes `ε(z + cl H(T_z ω))` form a
locally finite family of closed sets; for `ε = 0` each "hole" is `∅` or `ℝᴺ` (Lean's `0⁻¹ = 0`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ} {Ω : Type*}

theorem closure_Ycell_subset : closure (Ycell : Set (Sp N)) ⊆ {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1} := by
  refine closure_minimal (fun y hy i => ⟨(hy i).1, (hy i).2.le⟩) ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

theorem isClosed_hole (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) (z : Fin N → ℤ) :
    IsClosed (hole A H ω ε z) :=
  isClosed_closure.preimage ((continuous_const_smul _).sub continuous_const)

/-- Local finiteness of the holes for `ε ≠ 0`. -/
theorem locallyFinite_hole (A : ZAction Ω N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (ω : Ω) {ε : ℝ} (hε : ε ≠ 0) (Z : Set (Fin N → ℤ)) :
    LocallyFinite fun z : Fin N → ℤ => {x | z ∈ Z ∧ x ∈ hole A H ω ε z} := by
  classical
  intro x
  set c := ε⁻¹
  have hc : Continuous fun y : Sp N => c • y := continuous_const_smul c
  refine ⟨{y | ∀ i, |c * y i - c * x i| < 1}, ?_, ?_⟩
  · refine IsOpen.mem_nhds ?_ (fun i => by simp)
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (continuous_abs.comp ((continuous_const.mul (continuous_apply i)).sub continuous_const))
      continuous_const
  · set M : ℤ := ⌈‖c • x‖⌉ + 2
    refine (Set.Finite.pi (t := fun _ : Fin N => Icc (-M) M) fun _ => finite_Icc _ _).subset ?_
    rintro z ⟨y, hyz, hy⟩
    simp only [Set.mem_pi, mem_univ, true_implies, mem_Icc]
    intro i
    obtain ⟨-, hyz⟩ := hyz
    simp only [hole, mem_ofPred_eq] at hyz
    have h1 := closure_Ycell_subset ((closure_mono (hHY _)) hyz) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zcast_apply] at h1
    have h2 := hy i
    have hxi : |c * x i| ≤ ‖c • x‖ := by
      have := norm_le_pi_norm (c • x) i
      simpa [Real.norm_eq_abs] using this
    have hM : ‖c • x‖ ≤ (⌈‖c • x‖⌉ : ℝ) := Int.le_ceil _
    have hzi1 : (z i : ℝ) ≤ M := by
      have := abs_lt.1 h2; have := abs_le.1 hxi
      push_cast [M]; linarith [h1.1]
    have hzi2 : (-(M : ℝ)) ≤ z i := by
      have := abs_lt.1 h2; have := abs_le.1 hxi
      push_cast [M]; linarith [h1.2]
    exact ⟨by exact_mod_cast hzi2, by exact_mod_cast hzi1⟩

theorem iUnion_hole_eq (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ)
    (Z : Set (Fin N → ℤ)) :
    (⋃ z ∈ Z, hole A H ω ε z) = ⋃ z, {x | z ∈ Z ∧ x ∈ hole A H ω ε z} := by
  ext x; simp only [mem_iUnion, exists_prop, mem_ofPred_eq]

/-- **`O_ε(ω)` is open**, for every `ε` and every `ω`. -/
theorem isOpen_Oeps {O : Set (Sp N)} (hOo : IsOpen O) (A : ZAction Ω N) {H : Ω → Set (Sp N)}
    (hHY : ∀ ω, H ω ⊆ Ycell) (ω : Ω) (ε : ℝ) : IsOpen (Oeps O A H ω ε) := by
  classical
  refine hOo.sdiff ?_
  by_cases hε : ε = 0
  · -- each hole is `∅` or `univ`
    subst hε
    have h : ∀ z, hole A H ω 0 z = ∅ ∨ hole A H ω 0 z = univ := by
      intro z
      by_cases hz : -zcast z ∈ closure (H (A.T z ω))
      · right; ext x; simp [hole, hz]
      · left; ext x; simp [hole, hz]
    by_cases hall : ∃ z ∈ Zeps O 0, hole A H ω 0 z = univ
    · obtain ⟨z, hz, hu⟩ := hall
      have : (⋃ z ∈ Zeps O 0, hole A H ω 0 z) = univ :=
        eq_univ_of_univ_subset (hu ▸ subset_biUnion_of_mem hz)
      rw [this]; exact isClosed_univ
    · push Not at hall
      have : (⋃ z ∈ Zeps O 0, hole A H ω 0 z) = ∅ := by
        simp only [iUnion_eq_empty]
        exact fun z hz => (h z).resolve_right (hall z hz)
      rw [this]; exact isClosed_empty
  · rw [iUnion_hole_eq]
    refine (locallyFinite_hole A hHY ω hε (Zeps O ε)).isClosed_iUnion fun z => ?_
    by_cases hz : z ∈ Zeps O ε
    · simpa [hz] using isClosed_hole A H ω ε z
    · simp [hz]

end StochHomog
