import Homogenization.Basic

/-!
# The boundary of a Lipschitz open set is `𝓛ᴺ`-null

Used in Remark 3.9 (c) (`|∂H(ω)| = 0` under (H₀)). Locally, the boundary is contained in the graph
of a Lipschitz function (definition `HasLipschitzBoundary` of the library `Homogenization`); such a
graph is null by Fubini, and countably many charts cover the boundary (Lindelöf).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

/-- The graph `{w : w₀ = g(w)}` of a continuous `g` independent of `w₀` is null. -/
theorem volume_graph_null {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Continuous g)
    (hg0 : ∀ w, g w = g (Function.update w 0 0)) :
    volume {w : Fin (n + 1) → ℝ | w 0 = g w} = 0 := by
  set h : (Fin n → ℝ) → ℝ := fun v => g (Fin.cons 0 v)
  have hh : Continuous h := hg.comp (continuous_const.finCons continuous_id)
  have hgw : ∀ w : Fin (n + 1) → ℝ, g w = h (Fin.tail w) := by
    intro w
    rw [hg0 w]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.tail]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  set G : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = h p.2}
  set G' : Set ((Fin n → ℝ) × ℝ) := {q | q.2 = h q.1}
  have hG' : MeasurableSet G' := (isClosed_eq continuous_snd (hh.comp continuous_fst)).measurableSet
  have hGswap : G = Prod.swap ⁻¹' G' := by ext p; simp [G, G']
  have hG : MeasurableSet G := by rw [hGswap]; exact hG'.preimage measurable_swap
  have hset : {w : Fin (n + 1) → ℝ | w 0 = g w} = e ⁻¹' G := by
    ext w
    simp only [mem_setOf_eq, mem_preimage, G, hgw w]
    rfl
  rw [hset, he.measure_preimage hG.nullMeasurableSet, Measure.volume_eq_prod, hGswap,
    (Measure.measurePreserving_swap).measure_preimage hG'.nullMeasurableSet]
  refine (Measure.measure_prod_null hG').2 (Eventually.of_forall fun v => ?_)
  have : Prod.mk v ⁻¹' G' = {h v} := by ext a; simp [G']
  simp [this]

variable {N : ℕ}

/-- **The boundary of a Lipschitz open set is null.** -/
theorem volume_frontier_null_of_lipschitz [NeZero N] {Ω : Set (Sp N)}
    (hΩ : HasLipschitzBoundary Ω) : volume (frontier Ω) = 0 := by
  -- local charts
  have hloc : ∀ x : frontier Ω, ∃ V : Set (Sp N), IsOpen V ∧ (x : Sp N) ∈ V ∧
      volume (frontier Ω ∩ V) = 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨T, g, K, U, hU, hgK, hg0, hiff⟩ := hΩ x hx
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, ?_⟩
    set φ : Sp N → ℝ := fun y => T (y - x) 0 - g (T (y - x))
    have hφ : Continuous φ := by
      have hT : Continuous fun y : Sp N => T (y - x) := T.continuous.comp (continuous_sub_right x)
      exact ((continuous_apply 0).comp hT).sub (hgK.continuous.comp hT)
    -- the boundary lies on the graph
    have hsub : frontier Ω ∩ interior U ⊆ (fun y => T (y - x)) ⁻¹' {w | w 0 = g w} := by
      rintro y ⟨hyf, hyU⟩
      simp only [mem_preimage, mem_setOf_eq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `y ∈ int Ω`
        have hopen : IsOpen ({z | φ z < 0} ∩ interior U) :=
          (isOpen_lt hφ continuous_const).inter isOpen_interior
        have hsubΩ : {z | φ z < 0} ∩ interior U ⊆ Ω := fun z hz =>
          (hiff z (interior_subset hz.2)).2 (by simpa [φ, sub_neg] using hz.1)
        have : y ∈ interior Ω := interior_maximal hsubΩ hopen ⟨by simpa [φ, sub_neg] using hlt, hyU⟩
        exact hyf.2 this
      · -- `y ∉ cl Ω`
        have hopen : IsOpen ({z | 0 < φ z} ∩ interior U) :=
          (isOpen_lt continuous_const hφ).inter isOpen_interior
        have hdisj : Disjoint ({z | 0 < φ z} ∩ interior U) Ω := by
          refine Set.disjoint_left.2 fun z hz hzΩ => ?_
          have := (hiff z (interior_subset hz.2)).1 hzΩ
          have h2 := hz.1
          simp only [mem_setOf_eq, φ] at h2
          linarith
        have hy : y ∈ {z | 0 < φ z} ∩ interior U := ⟨by simpa [φ, sub_pos] using hgt, hyU⟩
        obtain ⟨z, hz, hzΩ⟩ := (mem_closure_iff.1 hyf.1) _ hopen hy
        exact Set.disjoint_left.1 hdisj hz hzΩ
    refine measure_mono_null hsub ?_
    -- the graph is null, and so is its affine preimage
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst hn
    have hgr := volume_graph_null hgK.continuous hg0
    have h1 : (fun y : Sp (n + 1) => T (y - x)) ⁻¹' {w | w 0 = g w} =
        (fun y => y - x) ⁻¹' (T ⁻¹' {w | w 0 = g w}) := rfl
    rw [h1, show (fun y : Sp (n + 1) => y - x) = fun y => y + -x by funext y; abel,
      measure_preimage_add_right, Measure.addHaar_preimage_continuousLinearEquiv, hgr, mul_zero]
  -- countable cover
  choose V hVo hxV hVnull using hloc
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : frontier Ω ⊆ ⋃ x ∈ T, frontier Ω ∩ V x := by
    intro y hy
    have : y ∈ ⋃ x, V x := mem_iUnion.2 ⟨⟨y, hy⟩, hxV _⟩
    rw [← hTU] at this
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 this
    exact mem_iUnion₂.2 ⟨x, hxT, hy, hyx⟩
  exact measure_mono_null hcov ((measure_biUnion_null_iff hTc).2 fun x _ => hVnull x)

end StochHomog
