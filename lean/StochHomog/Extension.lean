import StochHomog.Reflection
import StochHomog.MinimizationAux
import StochHomog.CellGluing

/-!
# The extension theorem of Cioranescu–Saint Jean Paulin (`CitedCellExtension`)

For an open `H ⊆ Y = ]0,1[ᴺ` with Lipschitz boundary, `cl H ∩ ∂Y = ∅` and `Y ∖ cl H` connected,
we construct an extension operator `W^{1,p}(Y ∖ cl H) → W^{1,p}(Y)` by reflection in the
Lipschitz charts of `H` (`Reflection.lean`), glued with a smooth partition of unity, and get the
gradient-only bound from the Poincaré–Wirtinger inequality on `Y ∖ cl H` (cited).

This file: smooth partitions of unity and the localized product rule.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Manifold ContDiff

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- A finite smooth partition of unity on `ℝᴺ`, subordinate to an open cover of a closed set. -/
theorem exists_smooth_partition {ι : Type*} [Fintype ι] {s : Set (Sp N)} (hs : IsClosed s)
    (U : ι → Set (Sp N)) (hU : ∀ i, IsOpen (U i)) (hsU : s ⊆ ⋃ i, U i) :
    ∃ θ : ι → Sp N → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i)) ∧ (∀ i, tsupport (θ i) ⊆ U i) ∧
      (∀ i y, 0 ≤ θ i y) ∧ (∀ y ∈ s, ∑ i, θ i y = 1) ∧ ∀ y, ∑ i, θ i y ≤ 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Sp N) hs U hU hsU
  refine ⟨fun i => f i, fun i => (f i).contMDiff.contDiff, hf, fun i y => f.nonneg i y,
    fun y hy => ?_, fun y => ?_⟩
  · have := f.sum_eq_one hy
    rwa [finsum_eq_sum_of_fintype] at this
  · have := f.sum_le_one y
    rwa [finsum_eq_sum_of_fintype] at this

/-- A smooth cut-off equal to `1` on a neighbourhood of a compact set `K ⊆ V`, supported in `V`. -/
theorem exists_smooth_cutoff {K V : Set (Sp N)} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ tsupport χ ⊆ V ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ y ∈ W, χ y = 1 := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨θ, hθ, hθs, hθ0, hθ1, hθle⟩ := exists_smooth_partition (ι := Unit)
    (isClosed_cthickening (δ := δ) (E := K)) (fun _ => V) (fun _ => hV)
    (by rw [iUnion_const]; exact hδV)
  refine ⟨θ (), hθ (), hθs (), fun y => ⟨hθ0 () y, by simpa using hθle y⟩,
    thickening δ K, isOpen_thickening, self_subset_thickening hδ K, fun y hy => ?_⟩
  simpa using hθ1 y (thickening_subset_cthickening δ K hy)

/-- **Localized product rule.** If `w` has weak gradient `G` on the bounded open set `O`, `θ` is
smooth and `V ∩ tsupport θ ⊆ O` for an open `V`, then `θ • w` has weak gradient
`θ • G + ∇θ ⊗ w` on `V`. -/
theorem hasWeakGrad_smul_local {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {O V : Set (Sp N)}
    (hOo : IsOpen O) (hOb : Bornology.IsBounded O) {w : Sp N → Tgt m} {G : Sp N → Mat m N}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict O))
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict O)) (hwG : HasWeakGrad O w G)
    {θ : Sp N → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hV : IsOpen V) (hθs : V ∩ tsupport θ ⊆ O) :
    HasWeakGrad V (fun y => θ y • w y) (fun y => θ y • G y + (fderiv ℝ θ y).smulRight (w y)) := by
  intro ψ hψ hcs hsub v
  obtain ⟨χ, hχ, hχs, -, W, hWo, hKW, hχ1⟩ := exists_smooth_cutoff hcs hV hsub
  set φ : Sp N → ℝ := fun y => χ y * θ y
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hχ.mul hθ
  have hφs : tsupport φ ⊆ O := by
    refine fun y hy => hθs ⟨hχs (tsupport_mul_subset_left hy), tsupport_mul_subset_right hy⟩
  have h := HasWeakGrad.smul_contDiff_univ hOo hOb hw hG hwG hφ hφs ψ hψ hcs (subset_univ _) v
  have hφθ : ∀ y ∈ W, φ y = θ y := fun y hy => by simp [φ, hχ1 y hy]
  have hdφ : ∀ y ∈ W, fderiv ℝ φ y = fderiv ℝ θ y := fun y hy => by
    refine Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) ?_
    filter_upwards [hWo.mem_nhds hy] with z hz using hφθ z hz
  have e1 : ∫ y, fderiv ℝ ψ y v • (θ y • w y) = ∫ y, fderiv ℝ ψ y v • (φ y • w y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · simp only [hφθ y (hKW hy)]
    · simp [fderiv_eq_zero_of_notMem_tsupport hy]
  have e2 : ∫ y, ψ y • (θ y • G y + (fderiv ℝ θ y).smulRight (w y)) v =
      ∫ y, ψ y • (φ y • G y + (fderiv ℝ φ y).smulRight (w y)) v := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · simp only [hφθ y (hKW hy), hdφ y (hKW hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [e1, e2]
  exact h

/-- A pointwise domination `‖f‖ ≤ c ‖𝟙_O g‖` on `V` gives `‖f‖_{Lᵖ(V)} ≤ c ‖g‖_{Lᵖ(O)}`. -/
theorem eLpNorm_restrict_le_of_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ≥0∞} {V O : Set (Sp N)} (hV : MeasurableSet V) (hO : MeasurableSet O)
    {f : Sp N → E} {g : Sp N → F} {c : ℝ≥0} (h : ∀ y ∈ V, ‖f y‖ ≤ c * ‖O.indicator g y‖) :
    eLpNorm f p (volume.restrict V) ≤ c * eLpNorm g p (volume.restrict O) := by
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume.restrict V) (f := f)
    (g := O.indicator g) (c := c) ((ae_restrict_iff' hV).2 (Eventually.of_forall fun y hy => by
      have := h y hy
      rw [← NNReal.coe_le_coe]; simpa using this)) p
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hO]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Localization by a smooth function.** For `u ∈ W^{1,p}(O)` (`O` bounded open), `θ` smooth with
`|θ| ≤ a`, `‖∇θ‖ ≤ b` and `V ∩ tsupport θ ⊆ O` (`V` open), `θ u ∈ W^{1,p}(V)` with
`∇(θu) = θ ∇u + ∇θ ⊗ u`, `‖θu‖_{Lᵖ(V)} ≤ a‖u‖_{Lᵖ(O)}`,
`‖∇(θu)‖_{Lᵖ(V)} ≤ a‖∇u‖_{Lᵖ(O)} + b‖u‖_{Lᵖ(O)}`. -/
theorem W1p.smulLocal {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O V : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) (u : W1p N m p O) {θ : Sp N → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {a b : ℝ≥0} (hθa : ∀ y, ‖θ y‖ ≤ a) (hθb : ∀ y, ‖fderiv ℝ θ y‖ ≤ b) (hV : IsOpen V)
    (hθs : V ∩ tsupport θ ⊆ O) :
    ∃ w : W1p N m p V, (∀ y ∈ V, w.toFun y = θ y • u.toFun y) ∧
      (∀ y ∈ V, w.grad y = θ y • u.grad y + (fderiv ℝ θ y).smulRight (u.toFun y)) ∧
      eLpNorm w.toFun p (volume.restrict V) ≤ a * eLpNorm u.toFun p (volume.restrict O) ∧
      eLpNorm w.grad p (volume.restrict V) ≤
        a * eLpNorm u.grad p (volume.restrict O) + b * eLpNorm u.toFun p (volume.restrict O) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set q := p.toReal
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [hpq]; exact hp1⟩
  have hOm := hOo.measurableSet
  have hVm := hV.measurableSet
  set ut := O.indicator u.toFun
  set Gt := O.indicator u.grad
  have hut : ut =ᵐ[volume.restrict O] u.toFun := indicator_ae_eq_restrict hOm
  have hGt : Gt =ᵐ[volume.restrict O] u.grad := indicator_ae_eq_restrict hOm
  have hutm : AEStronglyMeasurable ut volume :=
    (aestronglyMeasurable_indicator_iff hOm).2 u.memLp.1
  have hGtm : AEStronglyMeasurable Gt volume :=
    (aestronglyMeasurable_indicator_iff hOm).2 u.memLp_grad.1
  have hw : HasWeakGrad O ut Gt := HasWeakGrad.congr_ae_on hOm u.weak hut.symm hGt.symm
  have hθ0 : ∀ y ∈ V, y ∉ O → θ y = 0 := fun y hy hyO =>
    image_eq_zero_of_notMem_tsupport fun h => hyO (hθs ⟨hy, h⟩)
  have hdθ0 : ∀ y ∈ V, y ∉ O → fderiv ℝ θ y = 0 := fun y hy hyO =>
    fderiv_eq_zero_of_notMem_tsupport fun h => hyO (hθs ⟨hy, h⟩)
  have hweak := hasWeakGrad_smul_local (p := q) hOo hOb (hpq ▸ u.memLp.ae_eq hut.symm)
    (hpq ▸ u.memLp_grad.ae_eq hGt.symm) hw hθ hV hθs
  have hdθc : Continuous fun y => fderiv ℝ θ y := hθ.continuous_fderiv (by simp)
  have hm1 : AEStronglyMeasurable (fun y => θ y • ut y) (volume.restrict V) :=
    (hθ.continuous.aestronglyMeasurable.smul hutm).restrict
  have hm2 : AEStronglyMeasurable (fun y => θ y • Gt y) (volume.restrict V) :=
    (hθ.continuous.aestronglyMeasurable.smul hGtm).restrict
  have hm3 : AEStronglyMeasurable (fun y => (fderiv ℝ θ y).smulRight (ut y)) (volume.restrict V) :=
    ((ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).aestronglyMeasurable_comp₂
      hdθc.aestronglyMeasurable hutm).restrict
  have b1 : eLpNorm (fun y => θ y • ut y) p (volume.restrict V) ≤
      a * eLpNorm u.toFun p (volume.restrict O) := by
    refine eLpNorm_restrict_le_of_le hVm hOm fun y _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hθa y) (norm_nonneg _)
  have b2 : eLpNorm (fun y => θ y • Gt y) p (volume.restrict V) ≤
      a * eLpNorm u.grad p (volume.restrict O) := by
    refine eLpNorm_restrict_le_of_le hVm hOm fun y _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hθa y) (norm_nonneg _)
  have b3 : eLpNorm (fun y => (fderiv ℝ θ y).smulRight (ut y)) p (volume.restrict V) ≤
      b * eLpNorm u.toFun p (volume.restrict O) := by
    refine eLpNorm_restrict_le_of_le hVm hOm fun y _ => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hθb y) (norm_nonneg _)
  have bg : eLpNorm (fun y => θ y • Gt y + (fderiv ℝ θ y).smulRight (ut y)) p
      (volume.restrict V) ≤
        a * eLpNorm u.grad p (volume.restrict O) + b * eLpNorm u.toFun p (volume.restrict O) :=
    (eLpNorm_add_le hm2 hm3 hp1).trans (add_le_add b2 b3)
  have hlt : ∀ x : ℝ≥0∞, x ≠ ⊤ → ∀ c : ℝ≥0, (c : ℝ≥0∞) * x < ⊤ := fun x hx c =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top hx.lt_top
  refine ⟨{ toFun := fun y => θ y • ut y
            grad := fun y => θ y • Gt y + (fderiv ℝ θ y).smulRight (ut y)
            memLp := ⟨hm1, b1.trans_lt (hlt _ u.memLp.eLpNorm_ne_top a)⟩
            memLp_grad := ⟨hm2.add hm3, bg.trans_lt (ENNReal.add_lt_top.2
              ⟨hlt _ u.memLp_grad.eLpNorm_ne_top a, hlt _ u.memLp.eLpNorm_ne_top b⟩)⟩
            weak := hweak }, fun y hy => ?_, fun y hy => ?_, b1, bg⟩
  · show θ y • ut y = θ y • u.toFun y
    by_cases hyO : y ∈ O
    · simp [ut, indicator_of_mem hyO]
    · simp [hθ0 y hy hyO]
  · show θ y • Gt y + (fderiv ℝ θ y).smulRight (ut y) =
      θ y • u.grad y + (fderiv ℝ θ y).smulRight (u.toFun y)
    by_cases hyO : y ∈ O
    · simp [ut, Gt, indicator_of_mem hyO]
    · simp [hθ0 y hy hyO, hdθ0 y hy hyO]

/-! ### Affine charts -/

/-- The Lipschitz constant used for the affine chart `y ↦ T(y - x)` and its inverse. -/
noncomputable def chartL (T : Sp N ≃L[ℝ] Sp N) : ℝ :=
  max 1 (max ‖(T : Sp N →L[ℝ] Sp N)‖ ‖(T.symm : Sp N →L[ℝ] Sp N)‖)

theorem one_le_chartL (T : Sp N ≃L[ℝ] Sp N) : 1 ≤ chartL T := le_max_left _ _

theorem dist_chart_le (T : Sp N ≃L[ℝ] Sp N) (y y' : Sp N) :
    dist (T y) (T y') ≤ chartL T * dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖T (y - y')‖ = ‖(T : Sp N →L[ℝ] Sp N) (y - y')‖ := rfl
    _ ≤ ‖(T : Sp N →L[ℝ] Sp N)‖ * ‖y - y'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ chartL T * ‖y - y'‖ := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)

theorem dist_chart_symm_le (T : Sp N ≃L[ℝ] Sp N) (y y' : Sp N) :
    dist (T.symm y) (T.symm y') ≤ chartL T * dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖T.symm (y - y')‖ = ‖(T.symm : Sp N →L[ℝ] Sp N) (y - y')‖ := rfl
    _ ≤ ‖(T.symm : Sp N →L[ℝ] Sp N)‖ * ‖y - y'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ chartL T * ‖y - y'‖ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

theorem biLipOn_chart (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) (S : Set (Sp N)) :
    BiLipOn (fun y => T (y - x)) S (chartL T) := fun y _ y' _ => by
  refine ⟨?_, ?_⟩
  · have := dist_chart_symm_le T (T (y - x)) (T (y' - x))
    simpa using this
  · have := dist_chart_le T (y - x) (y' - x)
    simpa using this

theorem biLipOn_chart_symm (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) (S : Set (Sp N)) :
    BiLipOn (fun z => T.symm z + x) S (chartL T) := fun z _ z' _ => by
  refine ⟨?_, ?_⟩
  · have := dist_chart_le T (T.symm z) (T.symm z')
    simpa using this
  · have := dist_chart_symm_le T z z'
    simpa using this

/-- Preimages of null sets under an affine chart are null. -/
theorem volume_preimage_chart (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) {S : Set (Sp N)}
    (hS : volume S = 0) : volume ((fun y => T (y - x)) ⁻¹' S) = 0 := by
  have e : (fun y => T (y - x)) ⁻¹' S = (fun y => y + -x) ⁻¹' (T ⁻¹' S) := by
    ext y; simp [sub_eq_add_neg]
  rw [e, measure_preimage_add_right, Measure.addHaar_preimage_continuousLinearEquiv, hS, mul_zero]

/-! ### Extension in one chart -/

theorem le_add_mul_add (a b X Y : ℝ≥0∞) : a * Y + b * X ≤ (a + b) * (X + Y) := by
  rw [add_mul, mul_add, mul_add]
  exact add_le_add le_add_self le_self_add

/-- **Extension in a Lipschitz chart.** In a chart `B` of the hole `H` (`y ∈ H ↔ z₀ < g(z')`,
`z = T(y - x)`), the localization `θ u` (`tsupport θ ⊆ B`) of `u ∈ W^{1,p}(O)` extends to
`E ∈ W^{1,p}(ℝᴺ)`: transport to the chart, reflect across the graph, transport back, and cut off
by `χ = 1` on `tsupport θ`. The constant does not depend on `u`. -/
theorem chart_extension [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O H B : Set (Sp N)}
    (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (hBo : IsOpen B) (hBb : Bornology.IsBounded B)
    (hBO : ∀ y ∈ B, y ∉ closure H → y ∈ O) (hOH : ∀ y ∈ O, y ∉ H)
    (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) {g : Sp N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0))
    (hchart : ∀ y ∈ B, (y ∈ H ↔ T (y - x) 0 < g (T (y - x))))
    {θ χ : Sp N → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {a b a' b' : ℝ≥0} (hθa : ∀ y, ‖θ y‖ ≤ a) (hθb : ∀ y, ‖fderiv ℝ θ y‖ ≤ b)
    (hχa : ∀ y, ‖χ y‖ ≤ a') (hχb : ∀ y, ‖fderiv ℝ χ y‖ ≤ b')
    (hθB : tsupport θ ⊆ B) (hχB : tsupport χ ⊆ B) (hχ1 : ∀ y ∈ tsupport θ, χ y = 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p N m p O, ∃ E : W1p N m p univ,
      (∀ᵐ y ∂volume.restrict O, E.toFun y = θ y • u.toFun y) ∧
      eLpNorm E.toFun p volume ≤ C * eLpNorm u.toFun p (volume.restrict O) ∧
      eLpNorm E.grad p volume ≤ C * (eLpNorm u.toFun p (volume.restrict O) +
        eLpNorm u.grad p (volume.restrict O)) := by
  set Φ : Sp N → Sp N := fun y => T (y - x)
  set Ψ : Sp N → Sp N := fun z => T.symm z + x
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z => by simp [Φ, Ψ]
  have hΨΦ : ∀ y, Ψ (Φ y) = y := fun y => by simp [Φ, Ψ]
  set L := chartL T
  have hL := one_le_chartL T
  set D := Dplus g
  have hDo : IsOpen D := isOpen_lt hg.continuous (continuous_apply 0)
  have hΦc : Continuous Φ := T.continuous.comp (continuous_id.sub continuous_const)
  set Vy := Φ ⁻¹' D
  have hVo : IsOpen Vy := hDo.preimage hΦc
  have hVθ : Vy ∩ tsupport θ ⊆ O := by
    rintro y ⟨hyV, hyθ⟩
    refine hBO y (hθB hyθ) fun hcl => ?_
    obtain ⟨z, hz, hzH⟩ := mem_closure_iff.1 hcl (B ∩ Vy) (hBo.inter hVo) ⟨hθB hyθ, hyV⟩
    exact lt_asymm hz.2 ((hchart z hz.1).1 hzH)
  have hImg : Ψ '' D = Vy := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; show Φ (Ψ z) ∈ D; rwa [hΦΨ]
    · intro hy; exact ⟨Φ y, hy, hΨΦ y⟩
  have hImg' : Φ '' univ = univ := by
    rw [image_univ]; exact eq_univ_of_forall fun z => ⟨Ψ z, hΦΨ z⟩
  set r₁ : ℝ≥0∞ := ENNReal.ofReal L ^ (N / p.toReal)
  set r₂ : ℝ≥0∞ := ENNReal.ofReal L ^ (1 + N / p.toReal)
  set k₁ : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * K + 1) ^ (N / p.toReal)
  set k₂ : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * K + 1) ^ (1 + N / p.toReal)
  have hr : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal L ^ c ≠ ⊤ := fun c hc =>
    ENNReal.rpow_ne_top_of_nonneg hc ENNReal.ofReal_ne_top
  have hk : ∀ c : ℝ, 0 ≤ c → 1 + ENNReal.ofReal (2 * K + 1) ^ c ≠ ⊤ := fun c hc =>
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg hc ENNReal.ofReal_ne_top⟩
  have hNp : 0 ≤ (N : ℝ) / p.toReal := by positivity
  set c₁ : ℝ≥0∞ := r₁ * (k₁ * r₁)
  set c₂ : ℝ≥0∞ := r₂ * (k₂ * r₂)
  have hc₁ : c₁ ≠ ⊤ := ENNReal.mul_ne_top (hr _ hNp) (ENNReal.mul_ne_top (hk _ hNp) (hr _ hNp))
  have hc₂ : c₂ ≠ ⊤ := ENNReal.mul_ne_top (hr _ (by positivity))
    (ENNReal.mul_ne_top (hk _ (by positivity)) (hr _ (by positivity)))
  refine ⟨(a' + b') * ((c₁ + c₂) * (a + b)), ?_, fun u => ?_⟩
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hc₁, hc₂⟩)
      (by simp))
  set X := eLpNorm u.toFun p (volume.restrict O)
  set Y := eLpNorm u.grad p (volume.restrict O)
  obtain ⟨w₁, hw₁, -, hw₁n, hw₁g⟩ := W1p.smulLocal hp hOo hOb u hθ hθa hθb hVo hVθ
  obtain ⟨w₂, hw₂, hw₂n, hw₂g⟩ := citedBiLipComposition (m := m) hp D Vy Ψ L hDo hVo hL
    (biLipOn_chart_symm T x D) hImg w₁
  obtain ⟨w₃, hw₃, hw₃n, hw₃g⟩ := reflect_W1p hp hg hg0 w₂
  obtain ⟨w₄, hw₄, hw₄n, hw₄g⟩ := citedBiLipComposition (m := m) hp univ univ Φ L isOpen_univ
    isOpen_univ hL (biLipOn_chart T x univ) hImg' w₃
  obtain ⟨E, hE, -, hEn, hEg⟩ := W1p.smulLocal hp hBo hBb (w₄.restrict (subset_univ B)) hχ hχa
    hχb isOpen_univ (by rw [univ_inter]; exact hχB)
  rw [Measure.restrict_univ] at hw₄n hw₄g hEn hEg
  have hB4 : eLpNorm w₄.toFun p (volume.restrict B) ≤ eLpNorm w₄.toFun p volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hB4g : eLpNorm w₄.grad p (volume.restrict B) ≤ eLpNorm w₄.grad p volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have n4 : eLpNorm w₄.toFun p volume ≤ c₁ * (a * X) :=
    hw₄n.trans (mul_le_mul_right (hw₃n.trans (mul_le_mul_right (hw₂n.trans
      (mul_le_mul_right hw₁n _)) _)) _) |>.trans_eq (by simp only [c₁]; ring)
  have g4 : eLpNorm w₄.grad p volume ≤ c₂ * (a * Y + b * X) :=
    hw₄g.trans (mul_le_mul_right (hw₃g.trans (mul_le_mul_right (hw₂g.trans
      (mul_le_mul_right hw₁g _)) _)) _) |>.trans_eq (by simp only [c₂]; ring)
  refine ⟨E, ?_, ?_, ?_⟩
  · have hnull := volume_preimage_chart T x (volume_graph_eq_zero hg hg0)
    have hae : ∀ᵐ y ∂volume, y ∉ Φ ⁻¹' {z : Sp N | z 0 = g z} :=
      (measure_eq_zero_iff_ae_notMem).1 hnull
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hOo.measurableSet] with y hy hyO
    have e1 : E.toFun y = χ y • reflFun g w₂.toFun (Φ y) := by
      rw [hE y (mem_univ _)]; show χ y • w₄.toFun y = _; rw [hw₄ y (mem_univ _), hw₃]
    rw [e1]
    by_cases hyB : y ∈ B
    · have hnH := hOH y hyO
      have hle : ¬ (Φ y 0 < g (Φ y)) := fun h => hnH ((hchart y hyB).2 h)
      have hne : Φ y 0 ≠ g (Φ y) := hy
      have hD : Φ y ∈ D := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm hne)
      have e2 : reflFun g w₂.toFun (Φ y) = θ y • u.toFun y := by
        unfold reflFun
        rw [if_pos (le_of_lt hD), hw₂ _ hD, hΨΦ, hw₁ y hD]
      rw [e2, smul_smul]
      by_cases hθy : θ y = 0
      · simp [hθy]
      · rw [hχ1 y (subset_tsupport _ hθy), one_mul]
    · have h1 : θ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyB (hθB h)
      have h2 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyB (hχB h)
      simp [h1, h2]
  · calc eLpNorm E.toFun p volume ≤ a' * (c₁ * (a * X)) :=
          hEn.trans (mul_le_mul_right (hB4.trans n4) _)
      _ ≤ (a' + b') * ((c₁ + c₂) * ((a + b) * X)) := by
          gcongr
          · exact le_self_add
          · exact le_self_add
          · exact le_self_add
      _ = (a' + b') * ((c₁ + c₂) * (a + b)) * X := by ring
  · calc eLpNorm E.grad p volume ≤ a' * (c₂ * (a * Y + b * X)) + b' * (c₁ * (a * X)) :=
          hEg.trans (add_le_add (mul_le_mul_right (hB4g.trans g4) _)
            (mul_le_mul_right (hB4.trans n4) _))
      _ ≤ a' * ((c₁ + c₂) * ((a + b) * (X + Y))) + b' * ((c₁ + c₂) * ((a + b) * (X + Y))) := by
          gcongr
          · exact le_add_self
          · exact le_add_mul_add _ _ _ _
          · exact le_self_add
          · exact le_self_add
          · exact le_self_add
      _ = (a' + b') * ((c₁ + c₂) * (a + b)) * (X + Y) := by ring

/-! ### Sums in `W^{1,p}` and bounds of smooth compactly supported functions -/

/-- The zero element of `W^{1,p}(Ω)`. -/
def W1p.zeroW {p : ℝ≥0∞} (Ω : Set (Sp N)) : W1p N m p Ω where
  toFun := 0
  grad := 0
  memLp := MemLp.zero (ε := Tgt m)
  memLp_grad := MemLp.zero (ε := Mat m N)
  weak := fun ψ _ _ _ v => by
    simp only [Pi.zero_apply, smul_zero, integral_zero, zero_apply, neg_zero]

/-- The sum of two elements of `W^{1,p}(Ω)` (`Ω` bounded open). -/
noncomputable def W1p.addW {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (u v : W1p N m p Ω) : W1p N m p Ω where
  toFun := u.toFun + v.toFun
  grad := u.grad + v.grad
  memLp := memLp_add' u.memLp v.memLp
  memLp_grad := memLp_add' u.memLp_grad v.memLp_grad
  weak := HasWeakGrad.add hΩo hΩb u.memLp u.memLp_grad v.memLp v.memLp_grad u.weak v.weak

/-- Finite sums in `W^{1,p}(Ω)`. -/
theorem W1p.exists_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (Sp N)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {ι : Type*} (s : Finset ι) (u : ι → W1p N m p Ω) :
    ∃ w : W1p N m p Ω, w.toFun = ∑ i ∈ s, (u i).toFun ∧ w.grad = ∑ i ∈ s, (u i).grad := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W1p.zeroW Ω, by simp [W1p.zeroW], by simp [W1p.zeroW]⟩
  | insert i s hi ih =>
    obtain ⟨w, hw, hwg⟩ := ih
    refine ⟨W1p.addW hΩo hΩb (u i) w, ?_, ?_⟩
    · rw [Finset.sum_insert hi, ← hw]; rfl
    · rw [Finset.sum_insert hi, ← hwg]; rfl

/-- A smooth function with compact support and its derivative are bounded. -/
theorem exists_bounds_of_contDiff {θ : Sp N → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hcs : HasCompactSupport θ) :
    ∃ a b : ℝ≥0, (∀ y, ‖θ y‖ ≤ a) ∧ ∀ y, ‖fderiv ℝ θ y‖ ≤ b := by
  obtain ⟨A, hA⟩ := hθ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B, hB⟩ := (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  exact ⟨A.toNNReal, B.toNNReal, fun y => (hA y).trans (Real.le_coe_toNNReal A),
    fun y => (hB y).trans (Real.le_coe_toNNReal B)⟩

/-! ### Globalization -/

/-- **Extension operator with the full norm** (`‖∇E u‖ ≤ C(‖u‖ + ‖∇u‖)`): charts of the hole,
partition of unity, reflection in each chart. -/
theorem exists_extension_full [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {H : Set (Sp N)} (hHo : IsOpen H) (hHY : H ⊆ cubeK 1) (hLip : HasLipschitzBoundary H)
    (hdisj : Disjoint (closure H) (frontier (cubeK (N := N) 1))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p N m p (cubeK 1 \ closure H), ∃ E : W1p N m p (cubeK 1),
      E.toFun =ᵐ[volume.restrict (cubeK 1 \ closure H)] u.toFun ∧
      eLpNorm E.toFun p (volume.restrict (cubeK 1)) ≤
        C * eLpNorm u.toFun p (volume.restrict (cubeK 1 \ closure H)) ∧
      eLpNorm E.grad p (volume.restrict (cubeK 1)) ≤
        C * (eLpNorm u.toFun p (volume.restrict (cubeK 1 \ closure H)) +
          eLpNorm u.grad p (volume.restrict (cubeK 1 \ closure H))) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set Y : Set (Sp N) := cubeK 1
  set O := Y \ closure H
  have hYo : IsOpen Y := isOpen_cube _ _
  have hYb : Bornology.IsBounded Y := isBounded_cube _ _
  have hclY : closure H ⊆ Y := by
    intro y hy
    by_contra hyY
    have hfr : y ∈ frontier Y := ⟨closure_mono hHY hy, by rwa [hYo.interior_eq]⟩
    exact Set.disjoint_left.1 hdisj hy hfr
  have hclc : IsCompact (closure H) := (hYb.subset hHY).isCompact_closure
  have hOo : IsOpen O := hYo.sdiff isClosed_closure
  have hOb : Bornology.IsBounded O := hYb.subset diff_subset
  have hOm := hOo.measurableSet
  have hfrc : IsCompact (frontier H) :=
    hclc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hOH : ∀ y ∈ O, y ∉ H := fun y hy h => hy.2 (subset_closure h)
  -- the charts
  have hch : ∀ x ∈ frontier H, ∃ T : Sp N ≃L[ℝ] Sp N, ∃ g : Sp N → ℝ, ∃ K : ℝ≥0, ∃ r : ℝ,
      0 < r ∧ ball x r ⊆ Y ∧ LipschitzWith K g ∧ (∀ z, g z = g (update z 0 0)) ∧
        ∀ y ∈ ball x r, (y ∈ H ↔ T (y - x) 0 < g (T (y - x))) := by
    intro x hx
    obtain ⟨T, g, K, U, hU, hg, hg0, hiff⟩ := hLip x hx
    have hxY : x ∈ Y := hclY (frontier_subset_closure hx)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hYo.mem_nhds hxY))
    exact ⟨T, g, K, r, hr, fun y hy => (hrU hy).2, hg, hg0, fun y hy => hiff y (hrU hy).1⟩
  choose! T g K r hr hrY hg hg0 hiff using hch
  obtain ⟨t, ht⟩ := hfrc.elim_finite_subcover (fun x : frontier H => ball (x : Sp N) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  set c : t → Sp N := fun j => ((j : frontier H) : Sp N)
  have hcf : ∀ j, c j ∈ frontier H := fun j => (j : frontier H).2
  set U : Option t → Set (Sp N) := fun i => Option.elim i H (fun j => ball (c j) (r (c j)))
  have hUo : ∀ i, IsOpen (U i) := fun i => by
    cases i with
    | none => exact hHo
    | some j => exact isOpen_ball
  have hUY : ∀ i, U i ⊆ Y := fun i => by
    cases i with
    | none => exact hHY
    | some j => exact hrY _ (hcf j)
  have hcov : closure H ⊆ ⋃ i, U i := by
    intro y hy
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact mem_iUnion.2 ⟨none, hy⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
  obtain ⟨δ, hδ, hδU⟩ := hclc.exists_cthickening_subset_open (isOpen_iUnion hUo) hcov
  obtain ⟨θ, hθ, hθs, hθ0, hθ1, hθle⟩ := exists_smooth_partition (isClosed_cthickening (δ := δ)
    (E := closure H)) U hUo hδU
  have hθc : ∀ i, HasCompactSupport (θ i) := fun i =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hYb.subset ((hθs i).trans (hUY i)))
  have hbd : ∀ i, ∃ a b : ℝ≥0, (∀ y, ‖θ i y‖ ≤ a) ∧ ∀ y, ‖fderiv ℝ (θ i) y‖ ≤ b := fun i =>
    exists_bounds_of_contDiff (hθ i) (hθc i)
  choose a b ha hb using hbd
  -- the second cut-offs
  have hcut : ∀ j : t, ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ ball (c j) (r (c j)) ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        ∀ y ∈ tsupport (θ (some j)), χ y = 1 := fun j => by
    obtain ⟨χ, h1, h2, h3, W, -, hKW, hW⟩ := exists_smooth_cutoff (hθc (some j)) isOpen_ball
      (hθs (some j))
    exact ⟨χ, h1, h2, h3, fun y hy => hW y (hKW hy)⟩
  choose χ hχ hχs hχ01 hχ1 using hcut
  have hχc : ∀ j, HasCompactSupport (χ j) := fun j =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (hYb.subset ((hχs j).trans (hrY _ (hcf j))))
  have hχbd : ∀ j, ∃ a b : ℝ≥0, (∀ y, ‖χ j y‖ ≤ a) ∧ ∀ y, ‖fderiv ℝ (χ j) y‖ ≤ b := fun j =>
    exists_bounds_of_contDiff (hχ j) (hχc j)
  choose a' b' ha' hb' using hχbd
  -- extension in each chart
  have hext := fun j : t => chart_extension (m := m) hp hOo hOb isOpen_ball
    (hYb.subset (hrY _ (hcf j))) (fun y hy hn => ⟨hrY _ (hcf j) hy, hn⟩) hOH (T (c j)) (c j)
    (hg _ (hcf j)) (hg0 _ (hcf j)) (hiff _ (hcf j)) (hθ (some j)) (hχ j) (ha (some j))
    (hb (some j)) (ha' j) (hb' j) (hθs (some j)) (hχs j) (hχ1 j)
  choose Cj hCj hE using hext
  -- the remaining part
  set θ₀ : Sp N → ℝ := fun y => 1 - ∑ i, θ i y
  have hθ₀ : ContDiff ℝ (⊤ : ℕ∞) θ₀ := contDiff_const.sub (ContDiff.sum fun i _ => hθ i)
  have hθ₀a : ∀ y, ‖θ₀ y‖ ≤ (1 : ℝ≥0) := fun y => by
    have h0 : 0 ≤ ∑ i, θ i y := Finset.sum_nonneg fun i _ => hθ0 i y
    rw [Real.norm_eq_abs, abs_le]; simp only [NNReal.coe_one, θ₀]
    constructor <;> linarith [hθle y]
  have hθ₀b : ∀ y, ‖fderiv ℝ θ₀ y‖ ≤ ∑ i, b i := fun y => by
    have hd : HasFDerivAt θ₀ (-∑ i, fderiv ℝ (θ i) y) y :=
      (HasFDerivAt.fun_sum fun i _ =>
        ((hθ i).differentiable (by simp) y).hasFDerivAt).const_sub 1
    rw [hd.fderiv, norm_neg, NNReal.coe_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i y)
  have hθ₀s : Y ∩ tsupport θ₀ ⊆ O := by
    have hz : support θ₀ ⊆ (thickening δ (closure H))ᶜ := fun y hy hyt => hy (by
      simp only [θ₀, hθ1 y (thickening_subset_cthickening δ _ hyt), sub_self])
    rintro y ⟨hyY, hyt⟩
    exact ⟨hyY, fun hcl => closure_minimal hz (isOpen_thickening.isClosed_compl) hyt
      (self_subset_thickening hδ _ hcl)⟩
  refine ⟨∑ j, Cj j + (1 + ∑ i, (b i : ℝ≥0∞)), ?_, fun u => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => hCj j,
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun i _ => by simp⟩⟩
  set X := eLpNorm u.toFun p (volume.restrict O)
  set Z := eLpNorm u.grad p (volume.restrict O)
  choose E hEae hEn hEg using fun j => hE j u
  obtain ⟨F₀, hF₀, -, hF₀n, hF₀g⟩ := W1p.smulLocal hp hOo hOb u hθ₀ hθ₀a hθ₀b hYo hθ₀s
  obtain ⟨S, hS, hSg⟩ := W1p.exists_sum hYo hYb Finset.univ fun j => (E j).restrict (subset_univ Y)
  refine ⟨W1p.addW hYo hYb S F₀, ?_, ?_, ?_⟩
  · have hall : ∀ᵐ y ∂volume.restrict O, ∀ j, (E j).toFun y = θ (some j) y • u.toFun y :=
      ae_all_iff.2 hEae
    filter_upwards [hall, ae_restrict_mem hOm] with y hy hyO
    show S.toFun y + F₀.toFun y = u.toFun y
    rw [hS, hF₀ y hyO.1, Finset.sum_apply]
    have hnone : θ none y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hOH y hyO (hθs none h)
    simp only [W1p.restrict, hy, θ₀, Fintype.sum_option, hnone, zero_add, ← Finset.sum_smul,
      ← add_smul]
    simp
  · have hS1 : eLpNorm S.toFun p (volume.restrict Y) ≤ ∑ j, Cj j * X := by
      rw [hS]
      refine (eLpNorm_sum_le (fun j _ => ((E j).memLp.1.mono_measure
        (by rw [Measure.restrict_univ]; exact Measure.restrict_le_self))) hp1).trans
        (Finset.sum_le_sum fun j _ => ?_)
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hEn j)
    calc eLpNorm (S.toFun + F₀.toFun) p (volume.restrict Y)
        ≤ eLpNorm S.toFun p (volume.restrict Y) + eLpNorm F₀.toFun p (volume.restrict Y) :=
          eLpNorm_add_le S.memLp.1 F₀.memLp.1 hp1
      _ ≤ ∑ j, Cj j * X + 1 * X := add_le_add hS1 (by simpa using hF₀n)
      _ ≤ (∑ j, Cj j + (1 + ∑ i, (b i : ℝ≥0∞))) * X := by
          rw [add_mul, Finset.sum_mul]
          gcongr
          exact le_self_add
  · have hS1 : eLpNorm S.grad p (volume.restrict Y) ≤ ∑ j, Cj j * (X + Z) := by
      rw [hSg]
      refine (eLpNorm_sum_le (fun j _ => ((E j).memLp_grad.1.mono_measure
        (by rw [Measure.restrict_univ]; exact Measure.restrict_le_self))) hp1).trans
        (Finset.sum_le_sum fun j _ => ?_)
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hEg j)
    calc eLpNorm (S.grad + F₀.grad) p (volume.restrict Y)
        ≤ eLpNorm S.grad p (volume.restrict Y) + eLpNorm F₀.grad p (volume.restrict Y) :=
          eLpNorm_add_le (ε := Mat m N) (f := S.grad) (g := F₀.grad) S.memLp_grad.1
            F₀.memLp_grad.1 hp1
      _ ≤ ∑ j, Cj j * (X + Z) + (1 * Z + (∑ i, (b i : ℝ≥0∞)) * X) :=
          add_le_add hS1 (by simpa using hF₀g)
      _ ≤ ∑ j, Cj j * (X + Z) + (1 + ∑ i, (b i : ℝ≥0∞)) * (X + Z) := by
          gcongr; exact le_add_mul_add _ _ _ _
      _ = (∑ j, Cj j + (1 + ∑ i, (b i : ℝ≥0∞))) * (X + Z) := by
          simp only [add_mul, Finset.sum_mul]

/-! ### The gradient-only bound (Poincaré–Wirtinger) and the cited theorem -/

/-- **The extension theorem** (`Extension-Theorem`, Cioranescu–Saint Jean Paulin), for
`1 ≤ p < ∞`, assuming the Poincaré–Wirtinger inequality on the connected sets `]0,1[ᴺ ∖ cl H`
(cited). The operator is `P u = E(u - ⨍u) + ⨍u`, `E` from `exists_extension_full`. -/
theorem citedCellExtension_of_poincareWirtinger [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤)
    (hPW : ∀ H : Set (Sp N), IsOpen H → H ⊆ cubeK 1 → HasLipschitzBoundary H →
      Disjoint (closure H) (frontier (cubeK (N := N) 1)) → IsConnected (cubeK 1 \ closure H) →
        ∃ C₁ : ℝ≥0, CitedPoincareWirtinger (m := m) p (cubeK 1 \ closure H) C₁) :
    CitedCellExtension N m p := by
  intro H hHo hHY hLip hdisj hconn
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨C₁, hC₁⟩ := hPW H hHo hHY hLip hdisj hconn
  obtain ⟨C, hC, hE⟩ := exists_extension_full (m := m) hp hHo hHY hLip hdisj
  set Y : Set (Sp N) := cubeK 1
  set O := Y \ closure H
  have hYo : IsOpen Y := isOpen_cube _ _
  have hYb : Bornology.IsBounded Y := isBounded_cube _ _
  have hOo : IsOpen O := hYo.sdiff isClosed_closure
  have hOb : Bornology.IsBounded O := hYb.subset diff_subset
  have hO0 : volume O ≠ 0 := (hOo.measure_pos volume hconn.nonempty).ne'
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have hYt : volume Y ≠ ⊤ := hYb.measure_lt_top.ne
  set e : ℝ := 1 / p.toReal
  have he : 0 < e := by positivity
  have hOe0 : volume O ^ e ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hO0) hOt).ne'
  have hOet : volume O ^ e ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he.le hOt
  set ρ : ℝ≥0∞ := volume Y ^ e * (volume O ^ e)⁻¹
  have hρ : ρ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg he.le hYt)
    (ENNReal.inv_ne_top.2 hOe0)
  set C' : ℝ≥0∞ := (2 * C + ρ) + C * (C₁ + 1)
  have hC' : C' ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hC, hρ⟩,
      ENNReal.mul_ne_top hC (by simp)⟩
  have hconst : ∀ (S : Set (Sp N)) (d : Tgt m),
      eLpNorm (fun _ : Sp N => d) p (volume.restrict S) = ‖d‖ₑ * volume S ^ e := by
    intro S d
    rw [eLpNorm_const' d hp0 hp, Measure.restrict_apply_univ]
  -- the mean value bound `‖⨍u‖ 𝓛(Y)^{1/p} ≤ ρ ‖u‖`
  have hmean : ∀ u : W1p N m p O,
      ‖meanOn O u.toFun‖ₑ * volume O ^ e ≤ eLpNorm u.toFun p (volume.restrict O) :=
    fun u => enorm_meanOn_mul_le hp1 hp hO0 hOt u.memLp.1
  have hmeanY : ∀ u : W1p N m p O,
      ‖meanOn O u.toFun‖ₑ * volume Y ^ e ≤ ρ * eLpNorm u.toFun p (volume.restrict O) := by
    intro u
    calc ‖meanOn O u.toFun‖ₑ * volume Y ^ e
        = ‖meanOn O u.toFun‖ₑ * volume O ^ e * ρ := by
          simp only [ρ]
          rw [mul_comm (volume Y ^ e), ← mul_assoc, mul_assoc _ (volume O ^ e),
            ENNReal.mul_inv_cancel hOe0 hOet, mul_one]
      _ ≤ eLpNorm u.toFun p (volume.restrict O) * ρ := by gcongr; exact hmean u
      _ = ρ * eLpNorm u.toFun p (volume.restrict O) := mul_comm _ _
  -- the operator
  have hP : ∀ u : W1p N m p O, ∃ w : W1p N m p Y,
      w.toFun =ᵐ[volume.restrict O] u.toFun ∧
      eLpNorm w.toFun p (volume.restrict Y) ≤ C' * eLpNorm u.toFun p (volume.restrict O) ∧
      eLpNorm w.grad p (volume.restrict Y) ≤ C' * eLpNorm u.grad p (volume.restrict O) := by
    intro u
    set κ := meanOn O u.toFun
    set v := W1p.addConst hOo hOb u (-κ)
    obtain ⟨Ev, hEv, hEvn, hEvg⟩ := hE v
    refine ⟨W1p.addConst hYo hYb Ev κ, ?_, ?_, ?_⟩
    · filter_upwards [hEv] with y hy
      simp only [W1p.addConst_toFun, Pi.add_apply, hy, v]
      abel
    · have hv : eLpNorm v.toFun p (volume.restrict O) ≤
          2 * eLpNorm u.toFun p (volume.restrict O) := by
        simp only [v, W1p.addConst_toFun]
        refine (eLpNorm_add_le u.memLp.1 aestronglyMeasurable_const hp1).trans ?_
        rw [hconst, enorm_neg, two_mul]
        gcongr
        exact hmean u
      simp only [W1p.addConst_toFun]
      calc eLpNorm (Ev.toFun + fun _ => κ) p (volume.restrict Y)
          ≤ eLpNorm Ev.toFun p (volume.restrict Y) +
              eLpNorm (fun _ : Sp N => κ) p (volume.restrict Y) :=
            eLpNorm_add_le Ev.memLp.1 aestronglyMeasurable_const hp1
        _ ≤ C * (2 * eLpNorm u.toFun p (volume.restrict O)) +
              ρ * eLpNorm u.toFun p (volume.restrict O) := by
            rw [hconst]
            exact add_le_add (hEvn.trans (by gcongr)) (hmeanY u)
        _ = (2 * C + ρ) * eLpNorm u.toFun p (volume.restrict O) := by ring
        _ ≤ C' * eLpNorm u.toFun p (volume.restrict O) := by gcongr; exact le_self_add
    · have hvg : v.grad = u.grad := W1p.addConst_grad hOo hOb u (-κ)
      have hPWv : eLpNorm v.toFun p (volume.restrict O) ≤
          C₁ * eLpNorm u.grad p (volume.restrict O) := by
        have e : v.toFun = u.toFun - fun _ => meanOn O u.toFun := by
          funext y; simp [v, κ, sub_eq_add_neg]
        rw [e]; exact hC₁ u
      rw [W1p.addConst_grad]
      calc eLpNorm Ev.grad p (volume.restrict Y)
          ≤ C * (eLpNorm v.toFun p (volume.restrict O) + eLpNorm v.grad p (volume.restrict O)) :=
            hEvg
        _ ≤ C * (C₁ * eLpNorm u.grad p (volume.restrict O) +
              1 * eLpNorm u.grad p (volume.restrict O)) := by
            rw [hvg, one_mul]; gcongr
        _ = C * (C₁ + 1) * eLpNorm u.grad p (volume.restrict O) := by ring
        _ ≤ C' * eLpNorm u.grad p (volume.restrict O) := by gcongr; exact le_add_self
  choose P hPeq hPn hPg using hP
  refine ⟨max 1 C'.toNNReal, le_max_left _ _, P, ⟨hPeq, fun v => ?_, fun v => ?_⟩⟩
  · refine (hPn v).trans ?_
    gcongr
    rw [← ENNReal.coe_toNNReal hC']
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  · refine (hPg v).trans ?_
    gcongr
    rw [← ENNReal.coe_toNNReal hC']
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)

end StochHomog
