import StochHomog.Prop32Cutoff

/-!
# Gluing finitely many `W^{1,p}_0` correctors on disjoint cubes (Step 2 of Proposition 3.2)

For pairwise disjoint open cubes `Q_i ⊆ O` (`i < n`) and `φᵢ ∈ W^{1,p}_0(Q_i;ℝᵐ)`, the sum
`Φ = ∑_{i<n} φᵢ` lies in `W^{1,p}_0(O;ℝᵐ)`, coincides with `φ_j` (and `∇Φ` with `∇φ_j`) a.e. on
`Q_j`, and vanishes with its gradient a.e. on `O ∖ ⋃_{i<n} Q_i`; `u + Φ ∈ W^{1,p}(O;ℝᵐ)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `u + Φ ∈ W^{1,p}(O;ℝᵐ)` for `u ∈ W^{1,p}(O;ℝᵐ)` and `Φ ∈ W^{1,p}_0(O;ℝᵐ)`. -/
noncomputable def W1p.addW1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) (u : W1p N m p O) (Φ : (Sp N → Tgt m) × (Sp N → Mat m N))
    (hΦ : Φ ∈ W1p0ae p O) : W1p N m p O where
  toFun := u.toFun + Φ.1
  grad := u.grad + Φ.2
  memLp := memLp_add' u.memLp (hΦ.2.1.restrict O)
  memLp_grad := memLp_add' u.memLp_grad (hΦ.2.2.1.restrict O)
  weak := HasWeakGrad.add hOo hOb u.memLp u.memLp_grad (hΦ.2.1.restrict O)
    (hΦ.2.2.1.restrict O) u.weak (hΦ.2.2.2.mono (subset_univ O))

/-- The finite sum `∑_{i<n} φᵢ` as a pair. -/
noncomputable def finSum (φ : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)) (n : ℕ) :
    (Sp N → Tgt m) × (Sp N → Mat m N) :=
  (fun y => ∑ i ∈ Finset.range n, (φ i).1 y, fun y => ∑ i ∈ Finset.range n, (φ i).2 y)

theorem finSum_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)} {Q : ℕ → Set (Sp N)}
    (hQO : ∀ i, Q i ⊆ O) {φ : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφ : ∀ i, φ i ∈ W1p0ae p (Q i)) (n : ℕ) : finSum φ n ∈ W1p0ae p O := by
  induction n with
  | zero =>
    simpa [finSum] using zero_mem_W1p0ae (m := m) p O
  | succ n ih =>
    have h := W1p0ae.add (le_refl O) (hQO n) ih (hφ n)
    convert h using 1
    simp only [finSum, Finset.sum_range_succ]
    rfl

/-- On `Q_j`, `j < n`, the sum coincides a.e. with `φ_j` (function and gradient). -/
theorem finSum_ae_eq_on {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : ℕ → Set (Sp N)}
    (hQo : ∀ i, IsOpen (Q i)) (hQd : Pairwise fun i j => Disjoint (Q i) (Q j))
    {φ : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)} (hφ : ∀ i, φ i ∈ W1p0ae p (Q i))
    {n j : ℕ} (hj : j < n) :
    (finSum φ n).1 =ᵐ[volume.restrict (Q j)] (φ j).1 ∧
      (finSum φ n).2 =ᵐ[volume.restrict (Q j)] (φ j).2 := by
  have h1 : ∀ i ∈ Finset.range n, i ≠ j → (φ i).1 =ᵐ[volume.restrict (Q j)] 0 := by
    intro i _ hij
    rw [EventuallyEq, ae_restrict_iff' (hQo j).measurableSet]
    filter_upwards [(hφ i).1] with y hy hyQ
    exact hy (Set.disjoint_left.1 ((hQd hij).symm) hyQ)
  have h2 : ∀ i ∈ Finset.range n, i ≠ j → (φ i).2 =ᵐ[volume.restrict (Q j)] 0 :=
    fun i _ hij => W1p0ae.grad_ae_zero (hQo j) (hQd hij).symm (hφ i)
  have hall1 : ∀ᵐ y ∂(volume.restrict (Q j)), ∀ i ∈ Finset.range n, i ≠ j → (φ i).1 y = 0 :=
    (Finset.eventually_all _).2 fun i hi => by
      filter_upwards [(eventually_imp_distrib_left).2 fun hij => h1 i hi hij] with y hy
      intro hij; exact hy hij
  have hall2 : ∀ᵐ y ∂(volume.restrict (Q j)), ∀ i ∈ Finset.range n, i ≠ j → (φ i).2 y = 0 :=
    (Finset.eventually_all _).2 fun i hi => by
      filter_upwards [(eventually_imp_distrib_left).2 fun hij => h2 i hi hij] with y hy
      intro hij; exact hy hij
  have hjn : j ∈ Finset.range n := Finset.mem_range.2 hj
  constructor
  · filter_upwards [hall1] with y hy
    simp only [finSum]
    rw [Finset.sum_eq_single_of_mem j hjn fun i hi hij => hy i hi hij]
  · filter_upwards [hall2] with y hy
    simp only [finSum]
    rw [Finset.sum_eq_single_of_mem j hjn fun i hi hij => hy i hi hij]

/-- Off `⋃_{i<n} Q_i` (cubes), the sum and its gradient vanish a.e. -/
theorem finSum_ae_zero_off [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ → ℝ} {c : ℕ → Sp N}
    {φ : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N)} (hφ : ∀ i, φ i ∈ W1p0ae p (cube (r i) (c i)))
    (n : ℕ) {R : Set (Sp N)} (hR : MeasurableSet R)
    (hRQ : ∀ i ∈ Finset.range n, Disjoint R (cube (r i) (c i))) :
    (finSum φ n).1 =ᵐ[volume.restrict R] 0 ∧ (finSum φ n).2 =ᵐ[volume.restrict R] 0 := by
  have hfr : ∀ i, ∀ᵐ y ∂volume, y ∉ frontier (cube (r i) (c i)) := by
    intro i
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    by_cases hri : 0 < r i
    · rw [cube_eq_ball hri]
      exact measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)
    · rw [cube_eq_empty_of_nonpos (not_lt.1 hri), frontier_empty, measure_empty]
  have h1 : ∀ i ∈ Finset.range n, ∀ᵐ y ∂(volume.restrict R), (φ i).1 y = 0 := by
    intro i hi
    rw [ae_restrict_iff' hR]
    filter_upwards [(hφ i).1] with y hy hyR
    exact hy (Set.disjoint_left.1 (hRQ i hi) hyR)
  have h2 : ∀ i ∈ Finset.range n, ∀ᵐ y ∂(volume.restrict R), (φ i).2 y = 0 := by
    intro i hi
    have hU : IsOpen (closure (cube (r i) (c i)))ᶜ := isClosed_closure.isOpen_compl
    have h := W1p0ae.grad_ae_zero hU (disjoint_compl_left.mono_right subset_closure) (hφ i)
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet] at h
    rw [ae_restrict_iff' hR]
    filter_upwards [h, hfr i] with y hy hyf hyR
    refine hy fun hcl => hyf ?_
    rw [(isOpen_cube _ _).frontier_eq]
    exact ⟨hcl, fun hQ => Set.disjoint_left.1 (hRQ i hi) hyR hQ⟩
  constructor
  · filter_upwards [(Finset.eventually_all _).2 h1] with y hy
    simp only [finSum, Pi.zero_apply]
    exact Finset.sum_eq_zero hy
  · filter_upwards [(Finset.eventually_all _).2 h2] with y hy
    simp only [finSum, Pi.zero_apply]
    exact Finset.sum_eq_zero hy

/-- `∫_A F ≤ ∑_{j<n} ∫_{A ∩ Q_j} F + ∫_{A ∖ ⋃_{j<n} Q_j} F`. -/
theorem lintegral_le_sum_add_rest (F : Sp N → ℝ≥0∞) (A : Set (Sp N)) (Q : ℕ → Set (Sp N))
    (n : ℕ) :
    ∫⁻ y in A, F y ≤ (∑ j ∈ Finset.range n, ∫⁻ y in A ∩ Q j, F y) +
      ∫⁻ y in A \ ⋃ j ∈ Finset.range n, Q j, F y := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have h := ih A
    have hsplit : ∫⁻ y in A \ ⋃ j ∈ Finset.range n, Q j, F y ≤
        (∫⁻ y in A ∩ Q n, F y) + ∫⁻ y in A \ ⋃ j ∈ Finset.range (n + 1), Q j, F y := by
      refine (lintegral_mono_set ?_).trans (lintegral_union_le _ _ _)
      intro y hy
      by_cases hyQ : y ∈ Q n
      · exact Or.inl ⟨hy.1, hyQ⟩
      · refine Or.inr ⟨hy.1, ?_⟩
        rw [mem_iUnion₂]
        rintro ⟨j, hj, hyj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with hj' | rfl
        · exact hy.2 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj', hyj⟩)
        · exact hyQ hyj
    calc ∫⁻ y in A, F y
        ≤ (∑ j ∈ Finset.range n, ∫⁻ y in A ∩ Q j, F y) +
            ∫⁻ y in A \ ⋃ j ∈ Finset.range n, Q j, F y := h
      _ ≤ (∑ j ∈ Finset.range n, ∫⁻ y in A ∩ Q j, F y) + ((∫⁻ y in A ∩ Q n, F y) +
            ∫⁻ y in A \ ⋃ j ∈ Finset.range (n + 1), Q j, F y) := add_le_add le_rfl hsplit
      _ = _ := by rw [Finset.sum_range_succ, add_assoc]

/-- `limsup ∑_{i<n} aᵢ ≤ ∑_{i<n} limsup aᵢ` in `[0,∞]`. -/
theorem ennreal_limsup_sum_le {ι : Type*} {l : Filter ι} (a : ℕ → ι → ℝ≥0∞) (n : ℕ) :
    limsup (fun x => ∑ i ∈ Finset.range n, a i x) l ≤ ∑ i ∈ Finset.range n, limsup (a i) l := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ennreal_limsup_add_le _ _).trans (add_le_add ih le_rfl)

end StochHomog
