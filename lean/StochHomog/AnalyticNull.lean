import Mathlib

/-!
# Analytic sets are null-measurable

`AnalyticSet.nullMeasurableSet`: in a Polish space, an analytic set (continuous image of
`ℕ → ℕ`) is null-measurable for every s-finite measure (Lusin's theorem: analytic sets are
universally measurable).

Proof by measurable hulls along the Suslin scheme of the cylinders: with
`M_s = f(cyl s)` and `B_s = hull(M_s) ∩ cl M_s`, the sets `D_s = B_s ∖ ⋃_k B_{s k}` are null
(`M_s = ⋃_k M_{s k}`), and a point of `B_∅` outside `⋃_s D_s` lies on a branch `σ` with
`x ∈ cl f(cyl σ|n)` for all `n`, hence `x = f σ`.
-/

open MeasureTheory Set Filter Topology Metric

namespace StochHomog

/-- The cylinder of the finite sequence `s : Fin n → ℕ`. -/
def cyl (n : ℕ) (s : Fin n → ℕ) : Set (ℕ → ℕ) := {y | ∀ i : Fin n, y i = s i}

theorem cyl_zero (s : Fin 0 → ℕ) : cyl 0 s = univ := by
  ext y; simp only [cyl, mem_setOf_eq, mem_univ, iff_true]; exact fun i => i.elim0

theorem cyl_eq_iUnion (n : ℕ) (s : Fin n → ℕ) :
    cyl n s = ⋃ k, cyl (n + 1) (Fin.snoc s k) := by
  ext y
  simp only [cyl, mem_iUnion, mem_setOf_eq]
  constructor
  · intro h
    refine ⟨y n, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, h j]
  · rintro ⟨k, h⟩ i
    have := h i.castSucc
    simpa [Fin.snoc_castSucc] using this

/-- The cylinders around `σ` form a basis of neighbourhoods. -/
theorem exists_cyl_subset {σ : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hU : U ∈ 𝓝 σ) :
    ∃ n, cyl n (fun i => σ i) ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  refine ⟨I.sup id + 1, fun y hy => hIt fun i hi => ?_⟩
  have hi' : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have := hy ⟨i, hi'⟩
  simp only at this
  rw [this]
  exact mem_of_mem_nhds (ht i)

/-- **The range of a continuous map on `ℕ → ℕ` is null-measurable** for every s-finite measure. -/
theorem nullMeasurableSet_range_of_continuous {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] {f : (ℕ → ℕ) → X} (hf : Continuous f) :
    NullMeasurableSet (range f) μ := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set M : (n : ℕ) → (Fin n → ℕ) → Set X := fun n s => f '' cyl n s
  set B : (n : ℕ) → (Fin n → ℕ) → Set X := fun n s => toMeasurable μ (M n s) ∩ closure (M n s)
  have hBm : ∀ n s, MeasurableSet (B n s) := fun n s =>
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hMB : ∀ n s, M n s ⊆ B n s := fun n s =>
    subset_inter (subset_toMeasurable _ _) subset_closure
  set D : (n : ℕ) → (Fin n → ℕ) → Set X := fun n s => B n s \ ⋃ k, B (n + 1) (Fin.snoc s k)
  have hD : ∀ n s, μ (D n s) = 0 := by
    intro n s
    have ht : MeasurableSet (closure (M n s) \ ⋃ k, B (n + 1) (Fin.snoc s k)) :=
      isClosed_closure.measurableSet.diff (MeasurableSet.iUnion fun k => hBm _ _)
    have h1 : D n s = toMeasurable μ (M n s) ∩ (closure (M n s) \ ⋃ k, B (n + 1) (Fin.snoc s k)) := by
      ext x; simp only [D, B, mem_diff, mem_inter_iff]; tauto
    rw [h1, Measure.measure_toMeasurable_inter_of_sFinite ht]
    have h2 : M n s ∩ (closure (M n s) \ ⋃ k, B (n + 1) (Fin.snoc s k)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxM, -, hxU⟩
      apply hxU
      obtain ⟨y, hy, rfl⟩ := hxM
      rw [cyl_eq_iUnion] at hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨k, hMB _ _ ⟨y, hk, rfl⟩⟩
    rw [h2, measure_empty]
  set Nul := ⋃ n, ⋃ s : Fin n → ℕ, D n s
  have hNul : μ Nul = 0 := measure_iUnion_null fun n => measure_iUnion_null fun s => hD n s
  set B0 := B 0 Fin.elim0
  have hrange : range f = M 0 Fin.elim0 := by simp [M, cyl_zero, image_univ]
  have hsub : range f ⊆ B0 := hrange ▸ hMB 0 _
  have hsup : ∀ x ∈ B0, x ∉ Nul → x ∈ range f := by
    intro x hx0 hxN
    simp only [Nul, mem_iUnion, not_exists] at hxN
    have hstep : ∀ n s, x ∈ B n s → ∃ k, x ∈ B (n + 1) (Fin.snoc s k) := by
      intro n s hx
      by_contra h
      push_neg at h
      exact hxN n s ⟨hx, by simpa only [mem_iUnion, not_exists] using h⟩
    choose g hg using hstep
    let st : (n : ℕ) → {s : Fin n → ℕ // x ∈ B n s} := fun n =>
      Nat.rec ⟨Fin.elim0, hx0⟩ (fun n p => ⟨Fin.snoc p.1 (g n p.1 p.2), hg n p.1 p.2⟩) n
    set σ : ℕ → ℕ := fun i => (st (i + 1)).1 (Fin.last i)
    have hst : ∀ n (i : Fin n), (st n).1 i = σ i := by
      intro n
      induction n with
      | zero => intro i; exact i.elim0
      | succ n ih =>
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · show (Fin.snoc (st n).1 (g n (st n).1 (st n).2) : Fin (n + 1) → ℕ) (Fin.castSucc j) = _
          rw [Fin.snoc_castSucc, ih j]
          simp
    have hmem : ∀ n, x ∈ closure (f '' cyl n (fun i => σ i)) := by
      intro n
      have h := (st n).2
      have he : (st n).1 = fun i : Fin n => σ i := funext (hst n)
      rw [he] at h
      exact h.2
    refine ⟨σ, (eq_of_forall_dist_le fun ε hε => ?_).symm⟩
    obtain ⟨n, hn⟩ := exists_cyl_subset
      (hf.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (f σ) hε))
    have hcl : closure (f '' cyl n (fun i => σ i)) ⊆ closedBall (f σ) ε :=
      closure_minimal (image_subset_iff.2 hn) isClosed_closedBall
    exact mem_closedBall.1 (hcl (hmem n))
  refine (hBm 0 Fin.elim0).nullMeasurableSet.congr ?_
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx => ?_) hNul
    by_contra hxN
    exact hx.2 (hsup x hx.1 hxN)
  · rw [diff_eq_empty.2 hsub, measure_empty]

/-- **Analytic sets are null-measurable** for every s-finite measure (Lusin). -/
theorem AnalyticSet.nullMeasurableSet' {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : AnalyticSet s) (μ : Measure X) [SFinite μ] : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  · exact nullMeasurableSet_range_of_continuous μ hf

end StochHomog
