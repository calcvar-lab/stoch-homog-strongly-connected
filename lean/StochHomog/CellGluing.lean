import StochHomog.CellExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing weak gradients (Step 3 of the proof of Lemma 3.14)

The paper glues the restrictions of `P^ω_ε(v)` to the sets of a finite open covering "by using a
smooth partition of unity subordinated to this covering". We formalize this with cut-off functions
`θ_i ∈ C_c^∞(C_i)`, equal to `1` near compact sets `K_i ⊆ C_i` (the holes), the sets `C_i` (the
cells) being pairwise disjoint: `ψ = ∑ θ_i ψ + (1 - ∑ θ_i) ψ`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Manifold ContDiff

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem fderiv_apply_eq_zero_of_notMem_tsupport {φ : Sp N → ℝ} {y : Sp N}
    (hy : y ∉ tsupport φ) (v : Sp N) : fderiv ℝ φ y v = 0 := by
  have : fderiv ℝ φ y = 0 := by
    by_contra h
    exact hy (tsupport_fderiv_subset ℝ (subset_tsupport _ h))
  rw [this]; rfl

/-- The integrands of the weak formulation are integrable when `f, g` are integrable on the
compact subsets of `U` and `tsupport φ ⊆ U`. -/
theorem integrable_fderiv_smul {U : Set (Sp N)} {f : Sp N → Tgt m}
    (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K)
    {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ U) (v : Sp N) :
    Integrable (fun y => fderiv ℝ φ y v • f y) := by
  have hK : IsCompact (tsupport φ) := hcs
  have h1 : IntegrableOn f (tsupport φ) := hf _ hsupp hK
  have hc : Continuous fun y => fderiv ℝ φ y v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine (h1.continuousOn_smul hc.continuousOn hK).integrable_of_forall_notMem_eq_zero
    fun y hy => ?_
  simp [fderiv_apply_eq_zero_of_notMem_tsupport hy v]

theorem integrable_smul_apply {U : Set (Sp N)} {g : Sp N → Mat m N}
    (hg : ∀ K ⊆ U, IsCompact K → IntegrableOn g K)
    {φ : Sp N → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ U) (v : Sp N) :
    Integrable (fun y => φ y • g y v) := by
  have hK : IsCompact (tsupport φ) := hcs
  have h1 : IntegrableOn (fun y => g y v) (tsupport φ) :=
    ((ContinuousLinearMap.apply ℝ (Tgt m) v).integrable_comp
      (hg _ hsupp hK) :)
  refine (h1.continuousOn_smul hφ.continuousOn hK).integrable_of_forall_notMem_eq_zero
    fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

/-- Changing `f` and `g` on a null subset of `U` does not affect `HasWeakGrad U`. -/
theorem HasWeakGrad.congr_ae_on {U : Set (Sp N)} (hU : MeasurableSet U) {f f' : Sp N → Tgt m}
    {g g' : Sp N → Mat m N} (h : HasWeakGrad U f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakGrad U f' g' := by
  intro ψ hψ hcs hsupp v
  have hf' := (ae_restrict_iff' hU).1 hf
  have hg' := (ae_restrict_iff' hU).1 hg
  have e1 : ∫ y, fderiv ℝ ψ y v • f' y = ∫ y, fderiv ℝ ψ y v • f y := by
    refine integral_congr_ae (hf'.mono fun y hy => ?_)
    by_cases hyU : y ∈ U
    · change fderiv ℝ ψ y v • f' y = fderiv ℝ ψ y v • f y
      rw [hy hyU]
    · have : y ∉ tsupport ψ := fun h => hyU (hsupp h)
      simp [fderiv_apply_eq_zero_of_notMem_tsupport this v]
  have e2 : ∫ y, ψ y • g' y v = ∫ y, ψ y • g y v := by
    refine integral_congr_ae (hg'.mono fun y hy => ?_)
    by_cases hyU : y ∈ U
    · change ψ y • g' y v = ψ y • g y v
      rw [hy hyU]
    · have : y ∉ tsupport ψ := fun h => hyU (hsupp h)
      simp [image_eq_zero_of_notMem_tsupport this]
  rw [e1, e2]
  exact h ψ hψ hcs hsupp v

/-- **Gluing.** Let `U` be open, `(C_i)_{i ∈ s}` a finite family of pairwise disjoint sets
contained in `U`, `θ_i ∈ C_c^∞` with `tsupport θ_i ⊆ C_i` and `θ_i = 1` near `K_i`. If `f` has
weak gradient `g` on each `C_i` and on a set `V ⊇ U ∖ ⋃ K_i`, and `f, g` are integrable on the
compact subsets of `U`, then `f` has weak gradient `g` on `U`. -/
theorem hasWeakGrad_glue {ι : Type*} (s : Finset ι) {U V : Set (Sp N)} {C K : ι → Set (Sp N)}
    {θ : ι → Sp N → ℝ} (hθ : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (hθc : ∀ i ∈ s, HasCompactSupport (θ i)) (hθC : ∀ i ∈ s, tsupport (θ i) ⊆ C i)
    (hθ1 : ∀ i ∈ s, ∀ x ∈ K i, θ i =ᶠ[𝓝 x] fun _ => 1)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) (hCU : ∀ i ∈ s, C i ⊆ U)
    (hV : U \ ⋃ i ∈ s, K i ⊆ V)
    {f : Sp N → Tgt m} {g : Sp N → Mat m N} (hfV : HasWeakGrad V f g)
    (hfC : ∀ i ∈ s, HasWeakGrad (C i) f g)
    (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K)
    (hg : ∀ K ⊆ U, IsCompact K → IntegrableOn g K) :
    HasWeakGrad U f g := by
  intro ψ hψ hcs hsupp v
  classical
  -- the pieces
  set φ : ι → Sp N → ℝ := fun i y => θ i y * ψ y with hφdef
  set φ₀ : Sp N → ℝ := fun y => (1 - ∑ i ∈ s, θ i y) * ψ y with hφ₀def
  have hψeq : ∀ y, ψ y = (∑ i ∈ s, φ i y) + φ₀ y := by
    intro y; simp only [hφdef, hφ₀def, ← Finset.sum_mul]; ring
  have hφs : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (φ i) := fun i hi => (hθ i hi).mul hψ
  have hφ₀s : ContDiff ℝ (⊤ : ℕ∞) φ₀ :=
    (contDiff_const.sub (ContDiff.sum fun i hi => hθ i hi)).mul hψ
  have hφc : ∀ i ∈ s, HasCompactSupport (φ i) := fun i hi => (hθc i hi).mul_right
  have hφ₀c : HasCompactSupport φ₀ := hcs.mul_left
  have hφC : ∀ i ∈ s, tsupport (φ i) ⊆ C i := fun i hi =>
    (tsupport_mul_subset_left).trans (hθC i hi)
  have hφU : ∀ i ∈ s, tsupport (φ i) ⊆ U := fun i hi => (hφC i hi).trans (hCU i hi)
  have hφ₀U : tsupport φ₀ ⊆ U := tsupport_mul_subset_right.trans hsupp
  have hφ₀V : tsupport φ₀ ⊆ V := by
    intro x hx
    refine hV ⟨hφ₀U hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i hi hxK
    -- near `x`, `∑ θ_j = 1`
    have hxC : x ∈ C i := by
      have h1 := (hθ1 i hi x hxK).self_of_nhds
      exact hθC i hi (subset_tsupport _ (by simp [h1]))
    have hev : ∀ᶠ y in 𝓝 x, ∑ j ∈ s, θ j y = 1 := by
      have hθj : ∀ j ∈ s, j ≠ i → ∀ᶠ y in 𝓝 x, θ j y = 0 := by
        intro j hj hji
        have : x ∉ tsupport (θ j) := fun h =>
          Set.disjoint_left.1 (hdisj i hi j hj (Ne.symm hji)) hxC (hθC j hj h)
        exact (notMem_tsupport_iff_eventuallyEq.1 this)
      have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, j ≠ i → θ j y = 0 :=
        (s.eventually_all).2 fun j hj => by
          by_cases hji : j = i
          · exact Eventually.of_forall fun _ h => absurd hji h
          · exact (hθj j hj hji).mono fun y hy _ => hy
      filter_upwards [hall, hθ1 i hi x hxK] with y hy hy1
      rw [Finset.sum_eq_single i (fun j hj hji => hy j hj hji) (fun h => absurd hi h)]
      exact hy1
    have : φ₀ =ᶠ[𝓝 x] 0 := hev.mono fun y hy => by simp [hφ₀def, hy]
    exact (notMem_tsupport_iff_eventuallyEq.2 this) hx
  -- integrability
  have hif : ∀ i ∈ s, Integrable (fun y => fderiv ℝ (φ i) y v • f y) := fun i hi =>
    integrable_fderiv_smul hf (hφs i hi) (hφc i hi) (hφU i hi) v
  have hif₀ : Integrable (fun y => fderiv ℝ φ₀ y v • f y) :=
    integrable_fderiv_smul hf hφ₀s hφ₀c hφ₀U v
  have hig : ∀ i ∈ s, Integrable (fun y => φ i y • g y v) := fun i hi =>
    integrable_smul_apply hg (hφs i hi).continuous (hφc i hi) (hφU i hi) v
  have hig₀ : Integrable (fun y => φ₀ y • g y v) :=
    integrable_smul_apply hg hφ₀s.continuous hφ₀c hφ₀U v
  -- splitting the left-hand side
  have hψfun : ψ = fun y => (∑ i ∈ s, φ i y) + φ₀ y := funext hψeq
  have hder : ∀ y, fderiv ℝ ψ y v = (∑ i ∈ s, fderiv ℝ (φ i) y v) + fderiv ℝ φ₀ y v := by
    intro y
    have hd : ∀ i ∈ s, DifferentiableAt ℝ (φ i) y := fun i hi =>
      ((hφs i hi).differentiable (by simp)) y
    have hd₀ : DifferentiableAt ℝ φ₀ y := (hφ₀s.differentiable (by simp)) y
    rw [hψfun, fderiv_fun_add (DifferentiableAt.fun_sum hd) hd₀, fderiv_fun_sum hd]
    simp
  have lhs : ∫ y, fderiv ℝ ψ y v • f y =
      (∑ i ∈ s, ∫ y, fderiv ℝ (φ i) y v • f y) + ∫ y, fderiv ℝ φ₀ y v • f y := by
    simp_rw [hder, add_smul, Finset.sum_smul]
    rw [integral_add (integrable_finset_sum _ hif) hif₀, integral_finset_sum _ hif]
  have rhs : ∫ y, ψ y • g y v = (∑ i ∈ s, ∫ y, φ i y • g y v) + ∫ y, φ₀ y • g y v := by
    simp_rw [hψeq, add_smul, Finset.sum_smul]
    rw [integral_add (integrable_finset_sum _ hig) hig₀, integral_finset_sum _ hig]
  rw [lhs, rhs, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => hfC i hi (φ i) (hφs i hi) (hφc i hi) (hφC i hi) v
  · exact hfV φ₀ hφ₀s hφ₀c hφ₀V v

/-- Functions of `Lᵖ(U)`, `p ≥ 1`, are integrable on the compact subsets of `U`. -/
theorem MemLp.integrableOn_compact {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (Sp N)} {f : Sp N → E} (hf : MemLp f p (volume.restrict U)) :
    ∀ K ⊆ U, IsCompact K → IntegrableOn f K := by
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable hp

/-- A smooth cut-off equal to `1` near a compact set `K` and supported in an open set `U ⊇ K`. -/
theorem exists_bump_of_compact {K U : Set (Sp N)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ θ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      ∀ x ∈ K, θ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  set t := cthickening (δ / 2) K
  have hKt : K ⊆ interior t :=
    (self_subset_thickening (by positivity) K).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Sp N)) (n := (⊤ : ℕ∞)) hK.isClosed hKt
  have htc : IsCompact t := hK.cthickening
  have hsupp : tsupport f ⊆ t :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hf0 x h)) isClosed_cthickening
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, htc.of_isClosed_subset isClosed_closure hsupp,
    hsupp.trans ((cthickening_subset_thickening' hδ (by linarith) K).trans hδU),
    fun x hx => hf1.filter_mono (nhds_le_nhdsSet hx)⟩

end StochHomog
