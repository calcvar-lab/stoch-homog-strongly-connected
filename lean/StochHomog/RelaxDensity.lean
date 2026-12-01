import StochHomog.RelaxRecovery
import Homogenization.Mollify
import Homogenization.PwAffineInterp
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Upper bound in the relaxation of singular integrals: density

Fourth part of the proof of Theorem `Appendix-Singular-relax-Theorem` (`CitedSingularRelaxation`):
for an arbitrary bounded open set `D`, the functions of `W^{1,p}(D;ℝᵐ)` whose gradient is
locally constant at almost every point (`IsLocConstGrad`) are strongly dense in `W^{1,p}(D;ℝᵐ)`.

Proof (Meyers–Serrin + piecewise affine interpolation): a smooth partition of unity `(χⱼ)`
subordinate to an exhaustion of `D` by compacts; each `χⱼu ∈ W^{1,p}_0` is mollified (strong
`Lᵖ` convergence of mollifiers, `tendsto_lintegral_convolution_sub`) and the smooth function is
replaced by a piecewise affine function of `Aff₀` (`exists_Aff0_approx_of_contDiff`) on a finite
union of cubes; the locally finite sum of these piecewise affine functions is the approximant.

This file starts with a generalized dominated convergence theorem
(`tendsto_lintegral_of_dominated_limsup`).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Convolution Manifold ContDiff

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Generalized dominated convergence -/

/-- **Generalized dominated convergence** (in `ℝ≥0∞`): if `Fₙ ≤ Gₙ`, `Fₙ → f` and `Gₙ → g` a.e.,
`limsup ∫ Gₙ ≤ ∫ g < ∞`, then `∫ Fₙ → ∫ f`. -/
theorem tendsto_lintegral_of_dominated_limsup {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : ℕ → α → ℝ≥0∞} {f g : α → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ)
    (hG : ∀ n, AEMeasurable (G n) μ) (hle : ∀ n, F n ≤ᵐ[μ] G n)
    (hFl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGl : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hGint : limsup (fun n => ∫⁻ x, G n x ∂μ) atTop ≤ ∫⁻ x, g x ∂μ)
    (hgfin : ∫⁻ x, g x ∂μ < ⊤) :
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  have hfm : AEMeasurable f μ := aemeasurable_of_tendsto_metrizable_ae atTop hF hFl
  have hgm : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae atTop hG hGl
  have hfg : f ≤ᵐ[μ] g := by
    filter_upwards [hFl, hGl, ae_all_iff.2 hle] with x h1 h2 h3
    exact le_of_tendsto_of_tendsto' h1 h2 h3
  have hgfin' : ∀ᵐ x ∂μ, g x < ⊤ := ae_lt_top' hgm hgfin.ne
  -- Fatou for `Fₙ`
  have hinf : ∫⁻ x, f x ∂μ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := by
    calc ∫⁻ x, f x ∂μ = ∫⁻ x, liminf (fun n => F n x) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hFl] with x hx using hx.liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' hF
  -- Fatou for `Gₙ - Fₙ`
  set A := ∫⁻ x, f x ∂μ
  set B := ∫⁻ x, g x ∂μ
  have hAB : A ≤ B := lintegral_mono_ae hfg
  have hAfin : A < ⊤ := hAB.trans_lt hgfin
  have hgf : ∫⁻ x, (g x - f x) ∂μ = B - A := by
    have h : ∫⁻ x, (g x - f x) ∂μ + A = B := by
      rw [← lintegral_add_right' _ hfm]
      refine lintegral_congr_ae ?_
      filter_upwards [hfg] with x hx using tsub_add_cancel_of_le hx
    rw [← h, ENNReal.add_sub_cancel_right hAfin.ne]
  have hH : B - A ≤ liminf (fun n => ∫⁻ x, (G n x - F n x) ∂μ) atTop := by
    rw [← hgf]
    calc ∫⁻ x, (g x - f x) ∂μ = ∫⁻ x, liminf (fun n => G n x - F n x) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hFl, hGl, hgfin'] with x h1 h2 h3
          exact (ENNReal.Tendsto.sub h2 h1 (Or.inl h3.ne)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hG n).sub (hF n)
  have hsplit : ∀ n, ∫⁻ x, (G n x - F n x) ∂μ + ∫⁻ x, F n x ∂μ = ∫⁻ x, G n x ∂μ := fun n => by
    rw [← lintegral_add_right' _ (hF n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hle n] with x hx using tsub_add_cancel_of_le hx
  -- the upper bound
  have hsup : limsup (fun n => ∫⁻ x, F n x ∂μ) atTop ≤ A := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := by simpa using hε.ne'
    have hBA : B - A ≠ ⊤ := (tsub_le_self.trans_lt hgfin).ne
    have hc : ∀ᶠ n in atTop, B - A ≤ ∫⁻ x, (G n x - F n x) ∂μ + (ε / 2 : ℝ≥0) := by
      by_cases hsmall : B - A ≤ (ε / 2 : ℝ≥0)
      · exact Eventually.of_forall fun n => hsmall.trans le_add_self
      · push Not at hsmall
        have ht : B - A - (ε / 2 : ℝ≥0) < B - A :=
          ENNReal.sub_lt_self hBA (pos_of_gt hsmall).ne' hε2.ne'
        filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le hH)] with n hn
        exact tsub_le_iff_right.1 hn.le
    have hb : ∀ᶠ n in atTop, ∫⁻ x, G n x ∂μ < B + (ε / 2 : ℝ≥0) :=
      eventually_lt_of_limsup_lt (hGint.trans_lt (ENNReal.lt_add_right hgfin.ne hε2.ne'))
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hc, hb] with n hcn hbn
    have h1 : ∫⁻ x, F n x ∂μ + (B - A) ≤ (A + ε) + (B - A) := by
      calc ∫⁻ x, F n x ∂μ + (B - A)
          ≤ ∫⁻ x, F n x ∂μ + (∫⁻ x, (G n x - F n x) ∂μ + (ε / 2 : ℝ≥0)) := by gcongr
        _ = ∫⁻ x, G n x ∂μ + (ε / 2 : ℝ≥0) := by rw [← add_assoc, add_comm (∫⁻ x, F n x ∂μ),
              hsplit]
        _ ≤ B + (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := by gcongr
        _ = (A + ε) + (B - A) := by
            rw [add_assoc, ← ENNReal.coe_add, add_halves, add_right_comm,
              add_tsub_cancel_of_le hAB]
    exact (ENNReal.add_le_add_iff_right hBA).1 h1
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

/-! ### Strong `Lᵖ` convergence of mollifiers -/

/-- Mollifiers converge in `Lᵖ`: `∫ |ρₙ ⋆ g - g|ᵖ → 0` for `g ∈ Lᵖ(ℝᴺ)`. -/
theorem tendsto_lintegral_convolution_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℝ} (hq : 1 ≤ q) {g : Sp N → E} (hg : MemLp g (ENNReal.ofReal q) volume)
    (η : ℕ → ContDiffBump (0 : Sp N)) (hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0))
    (hη' : ∀ᶠ n in atTop, (η n).rOut ≤ 2 * (η n).rIn) :
    Tendsto (fun n => ∫⁻ x, ‖((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) x - g x‖ₑ ^ q)
      atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hloc : LocallyIntegrable g volume :=
    hg.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq)
  set c : ℕ → Sp N → E := fun n => (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g
  have hcc : ∀ n, Continuous (c n) := fun n =>
    (η n).hasCompactSupport_normed.continuous_convolution_left _
      ((η n).contDiff_normed (n := ⊤)).continuous hloc
  have hgm : AEMeasurable (fun x => ‖g x‖ₑ ^ q) volume := hg.1.enorm.pow_const _
  set K : ℝ≥0∞ := 2 ^ (q - 1)
  have hgfin : ∫⁻ x, ‖g x‖ₑ ^ q < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by simp; linarith : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top hg.2
    rwa [ENNReal.toReal_ofReal hq0.le] at h
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hη hη' hloc
  have h := tendsto_lintegral_of_dominated_limsup (μ := volume)
    (F := fun n x => ‖c n x - g x‖ₑ ^ q) (f := fun _ => 0)
    (G := fun n x => K * (‖c n x‖ₑ ^ q + ‖g x‖ₑ ^ q))
    (g := fun x => K * (‖g x‖ₑ ^ q + ‖g x‖ₑ ^ q))
    (fun n => (((hcc n).aestronglyMeasurable.sub hg.1).enorm.pow_const _))
    (fun n => (((hcc n).aestronglyMeasurable.enorm.pow_const _).add hgm).const_mul _)
    (fun n => Eventually.of_forall fun x => by
      calc ‖c n x - g x‖ₑ ^ q ≤ (‖c n x‖ₑ + ‖g x‖ₑ) ^ q :=
            ENNReal.rpow_le_rpow (enorm_sub_le) hq0.le
        _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
    (by
      filter_upwards [hae] with x hx
      have h1 : Tendsto (fun n => c n x - g x) atTop (𝓝 0) := by
        simpa using hx.sub_const (g x)
      have h2 := ((continuous_enorm.tendsto 0).comp h1)
      simp only [enorm_zero] at h2
      have h3 := (ENNReal.continuous_rpow_const (y := q)).tendsto 0 |>.comp h2
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq0] using h3)
    (by
      filter_upwards [hae] with x hx
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness))
      refine Tendsto.add ?_ tendsto_const_nhds
      exact ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hx))
    (by
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
        lintegral_add_right' _ hgm, lintegral_add_right' _ hgm]
      have h := W1p0.convolution_lintegral_norm_rpow_le hq hg (η n)
      exact mul_le_mul_right (add_le_add_left h _) _)
    (by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right' _ hgm]
      exact ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.2 ⟨hgfin, hgfin⟩))
  simpa using h

/-! ### `Lᵖ` helpers -/

theorem tendsto_eLpNorm_of_tendsto_lintegral {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    (hq : 0 < q) {F : ℕ → Sp N → E}
    (h : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ q) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  have := ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp h
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

theorem eLpNorm_le_of_bound_on {E : Type*} [NormedAddCommGroup E] {q : ℝ} (hq : 0 < q)
    {f : Sp N → E} {U : Set (Sp N)} (hU : MeasurableSet U) {C : ℝ}
    (hb : ∀ᵐ x ∂volume, x ∈ U → ‖f x‖ ≤ C) (h0 : ∀ᵐ x ∂volume, x ∉ U → f x = 0) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ volume U ^ q⁻¹ * ENNReal.ofReal C := by
  have heq : f =ᵐ[volume] U.indicator f := by
    filter_upwards [h0] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, hx hxU]
  rw [eLpNorm_congr_ae heq, eLpNorm_indicator_eq_eLpNorm_restrict hU]
  have h := eLpNorm_le_of_ae_bound (μ := volume.restrict U) (p := ENNReal.ofReal q)
    ((ae_restrict_iff' hU).2 hb)
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le] at h

/-! ### Approximation of one compactly supported piece -/

/-- **Approximation of a compactly supported `W^{1,p}_0` function by piecewise affine
functions.** If `v ∈ W^{1,p}_0` vanishes off a compact `S ⊆ W` (`W` open), then for every `ε > 0`
there is a finite union of cubes `W' ⊆ W` and `a ∈ Aff₀(W')` with `‖a - v‖_p ≤ ε` and
`‖∇a - ∇v‖_p ≤ ε` (mollification, then piecewise affine interpolation). -/
theorem exists_Aff0_approx_W1p0 [NeZero N] {q : ℝ} (hq : 1 ≤ q) {S W : Set (Sp N)}
    (hS : IsCompact S) (hW : IsOpen W) (hSW : S ⊆ W)
    {v : (Sp N → Tgt m) × (Sp N → Mat m N)} (hv : v ∈ W1p0 (ENNReal.ofReal q) S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W' : Set (Sp N), IsOpen W' ∧ Bornology.IsBounded W' ∧ W' ⊆ W ∧
      volume (frontier W') = 0 ∧ ∃ a ∈ (Aff0 W' : Set (Sp N → Tgt m)),
        eLpNorm (a - v.1) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ε ∧
        eLpNorm (fderiv ℝ a - v.2) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal ε := by
  have hq0 : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  obtain ⟨δ, hδ, hδW⟩ := hS.exists_cthickening_subset_open hW hSW
  -- `v` lives in a cube
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : Sp N)
  have hRpos : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hvc : v ∈ W1p0 (ENNReal.ofReal q) (cube (2 * max R 1) 0) := by
    refine W1p0.mono_of_subset (fun y hy => ?_) hv
    rw [cube_eq_ball (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
    exact ball_subset_ball (le_max_left _ _) (hR hy)
  -- the mollifiers
  set r : ℕ → ℝ := fun n => δ / (4 * ((n : ℝ) + 2)) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  set η : ℕ → ContDiffBump (0 : Sp N) := fun n =>
    ⟨r n, 2 * r n, hrpos n, by linarith [hrpos n]⟩ with hη
  have hηout : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => δ / 2 * (1 / ((n : ℝ) + 2))) atTop (𝓝 (δ / 2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [hη, hr]; field_simp; ring
  have hηle : ∀ n, (η n).rOut ≤ δ / 2 := fun n => by
    simp only [hη, hr]
    rw [show 2 * (δ / (4 * ((n : ℝ) + 2))) = δ / 2 * (1 / ((n : ℝ) + 2)) by field_simp; ring]
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
  have hη' : ∀ᶠ n in atTop, (η n).rOut ≤ 2 * (η n).rIn := Eventually.of_forall fun n => le_rfl
  have h1 := tendsto_eLpNorm_of_tendsto_lintegral hq0
    (tendsto_lintegral_convolution_sub hq hv.2.1 η hηout hη')
  have h2 := tendsto_eLpNorm_of_tendsto_lintegral hq0
    (tendsto_lintegral_convolution_sub hq hv.2.2.1 η hηout hη')
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := by simpa using hε
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (gt_mem_nhds hε2)).and
    (h2.eventually (gt_mem_nhds hε2))).exists
  set f : Sp N → Tgt m := (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] v.1 with hf
  have hloc : LocallyIntegrable v.1 volume := hv.2.1.locallyIntegrable hq1
  have hfcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (η n).hasCompactSupport_normed.contDiff_convolution_left _ ((η n).contDiff_normed) hloc
  have hfder : ∀ z, fderiv ℝ f z =
      ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] v.2) z := fun z =>
    W1p0.fderiv_convolution_eq_convolution_grad hq hvc (η n) z
  -- the support of `f`
  set K' := cthickening (δ / 2) S with hK'
  have hK'c : IsCompact K' := hS.cthickening
  have hsupp : support f ⊆ K' := by
    intro z hz
    have h := MeasureTheory.support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) (f := (η n).normed volume) (g := v.1) hz
    rw [(η n).support_normed_eq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have hbS : b ∈ S := by
      by_contra hbS; exact hb (hv.1 b hbS)
    refine mem_cthickening_of_dist_le _ b _ _ hbS ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    rw [mem_ball, dist_zero_right] at ha
    exact ha.le.trans (hηle n)
  have htsupp : tsupport f ⊆ K' := closure_minimal hsupp isClosed_cthickening
  have hfcs : HasCompactSupport f := HasCompactSupport.intro hK'c fun y hy =>
    notMem_support.1 fun h => hy (hsupp h)
  -- the finite union of cubes
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK'c (e := δ / 4) (by positivity)
  set W' : Set (Sp N) := ⋃ x ∈ t, ball x (δ / 4) with hW'
  have hW'o : IsOpen W' := isOpen_biUnion fun x _ => isOpen_ball
  have hW'b : Bornology.IsBounded W' := (Bornology.isBounded_biUnion htf).2 fun x _ => isBounded_ball
  have hW'W : W' ⊆ W := by
    refine iUnion₂_subset fun x hx => ?_
    refine (ball_subset_closedBall.trans ?_).trans hδW
    intro y hy
    have h1 : y ∈ cthickening (δ / 4) K' :=
      mem_cthickening_of_dist_le y x _ _ (htK hx) (mem_closedBall.1 hy)
    have h2 := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ δ / 4)
      (by positivity : (0 : ℝ) ≤ δ / 2) S h1
    exact cthickening_mono (by linarith) S h2
  have hW'f : volume (frontier W') = 0 := by
    set s := htf.toFinset
    have hW'eq : W' = ⋃ x ∈ s, cube (δ / 2) x := by
      simp only [hW', s, Set.Finite.mem_toFinset]
      refine iUnion₂_congr fun x _ => ?_
      rw [cube_eq_ball (by positivity), show δ / 2 / 2 = δ / 4 by ring]
    refine SubaddCube.frontier_null_of_finset s (fun _ => δ / 2) id (A := frontier W') ?_ ?_
    · simp only [id]; rw [← hW'eq]; exact frontier_subset_closure
    · simp only [id]; rw [← hW'eq, hW'o.frontier_eq]; exact disjoint_sdiff_left
  have hKW' : K' ⊆ W' := hcov
  -- the piecewise affine interpolation
  set V := (volume W').toReal with hV
  have hVeq : volume W' = ENNReal.ofReal V := (ENNReal.ofReal_toReal hW'b.measure_lt_top.ne).symm
  set ε' : ℝ := ε / 2 / (V ^ q⁻¹ + 1) with hε'
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hε'0 : 0 < ε' := by positivity
  have hbound : volume W' ^ q⁻¹ * ENNReal.ofReal ε' ≤ ENNReal.ofReal (ε / 2) := by
    rw [hVeq, ENNReal.ofReal_rpow_of_nonneg hV0 (by positivity), ← ENNReal.ofReal_mul
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ V ^ q⁻¹ := by positivity
    nlinarith
  obtain ⟨a, ha, hab, hag⟩ := exists_Aff0_approx_of_contDiff hW'o hW'b
    (hfcd.of_le (by simp)) hfcs (htsupp.trans hKW') hε'0
  obtain ⟨Ka, -, -, -, haL, ha0', -⟩ := Aff0.data ha
  have hf0 : ∀ y ∉ W', f y = 0 := fun y hy => notMem_support.1 fun h => hy (hKW' (hsupp h))
  have hcf : Continuous (fderiv ℝ f) := hfcd.continuous_fderiv (by simp)
  refine ⟨W', hW'o, hW'b, hW'W, hW'f, a, ha, ?_, ?_⟩
  · -- the function
    have e1 : eLpNorm (a - f) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_bound_on hq0 hW'o.measurableSet (C := ε')
        (Eventually.of_forall fun y _ => by show ‖a y - f y‖ ≤ ε'; exact hab y)
        (Eventually.of_forall fun y hy => by simp [ha0' y hy, hf0 y hy])).trans hbound
    calc eLpNorm (a - v.1) (ENNReal.ofReal q) volume
        = eLpNorm ((a - f) + (f - v.1)) (ENNReal.ofReal q) volume := by
          rw [sub_add_sub_cancel]
      _ ≤ eLpNorm (a - f) (ENNReal.ofReal q) volume + eLpNorm (f - v.1) (ENNReal.ofReal q) volume :=
          eLpNorm_add_le (haL.continuous.sub hfcd.continuous).aestronglyMeasurable
            (hfcd.continuous.aestronglyMeasurable.sub hv.2.1.1) hq1
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr; exact hn1.le
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  · -- the gradient
    have hfr : ∀ᵐ y ∂volume, y ∉ frontier W' := measure_eq_zero_iff_ae_notMem.1 hW'f
    have e2 : eLpNorm (fderiv ℝ a - fderiv ℝ f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_bound_on hq0 hW'o.measurableSet (C := ε') ?_ ?_).trans hbound
      · filter_upwards [hag] with y hy _
        simpa using hy
      · filter_upwards [hfr] with y hyf hy
        have hyc : y ∈ (closure W')ᶜ := fun h => by
          rw [closure_eq_self_union_frontier] at h; exact h.elim hy hyf
        have hloc1 : a =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
          exact ha0' z fun h => hz (subset_closure h)
        have hloc2 : f =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
          exact hf0 z fun h => hz (subset_closure h)
        simp only [Pi.sub_apply, hloc1.fderiv_eq, hloc2.fderiv_eq, fderiv_const_apply, sub_self]
    have hfd : fderiv ℝ f = (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] v.2 :=
      funext hfder
    have hm1 : AEStronglyMeasurable (fderiv ℝ a - fderiv ℝ f) volume :=
      (measurable_fderiv ℝ a).aestronglyMeasurable.sub hcf.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fderiv ℝ f - v.2) volume :=
      hcf.aestronglyMeasurable.sub hv.2.2.1.1
    calc eLpNorm (fderiv ℝ a - v.2) (ENNReal.ofReal q) volume
        = eLpNorm ((fderiv ℝ a - fderiv ℝ f) + (fderiv ℝ f - v.2)) (ENNReal.ofReal q) volume := by
          rw [sub_add_sub_cancel]
      _ ≤ eLpNorm (fderiv ℝ a - fderiv ℝ f) (ENNReal.ofReal q) volume +
            eLpNorm (fderiv ℝ f - v.2) (ENNReal.ofReal q) volume :=
          eLpNorm_add_le (ε := Mat m N) hm1 hm2 hq1
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr; rw [hfd]; exact hn2.le
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-! ### Helpers for locally finite sums -/

theorem lipschitzWith_sum_range {a : ℕ → Sp N → Tgt m} {K : ℕ → ℝ≥0}
    (h : ∀ j, LipschitzWith (K j) (a j)) (n : ℕ) :
    LipschitzWith (∑ j ∈ Finset.range n, K j) (fun y => ∑ j ∈ Finset.range n, a j y) := by
  induction n with
  | zero => simpa using LipschitzWith.const (0 : Tgt m)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

/-- A weak gradient can be checked locally: on the support of each test function, `φ` and `g`
coincide with a pair having a global weak gradient. -/
theorem hasWeakGrad_of_local {U : Set (Sp N)} {φ : Sp N → Tgt m} {g : Sp N → Mat m N}
    (h : ∀ ψ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ φ' : Sp N → Tgt m, ∃ g' : Sp N → Mat m N, HasWeakGrad univ φ' g' ∧
        (∀ y ∈ tsupport ψ, φ y = φ' y) ∧ ∀ᵐ y ∂volume, y ∈ tsupport ψ → g y = g' y) :
    HasWeakGrad U φ g := by
  intro ψ hψ hcs hsub v
  obtain ⟨φ', g', hw, hφ, hg⟩ := h ψ hψ hcs hsub
  have e1 : (fun y => fderiv ℝ ψ y v • φ y) = fun y => fderiv ℝ ψ y v • φ' y := by
    funext y
    by_cases hy : y ∈ tsupport ψ
    · rw [hφ y hy]
    · rw [fderiv_of_notMem_tsupport ℝ hy]; simp
  have e2 : (fun y => ψ y • g y v) =ᵐ[volume] fun y => ψ y • g' y v := by
    filter_upwards [hg] with y hy
    by_cases hyt : y ∈ tsupport ψ
    · rw [hy hyt]
    · rw [image_eq_zero_of_notMem_tsupport hyt]; simp
  rw [e1, integral_congr_ae e2]
  exact hw ψ hψ hcs (subset_univ _) v

theorem tendsto_partial_sum_of_locFin {E : Type*} [NormedAddCommGroup E] {D : Set (Sp N)}
    (hD : MeasurableSet D) {g : ℕ → Sp N → E} (hfin : ∀ x ∈ D, ∃ J, ∀ j ≥ J, g j x = 0) :
    ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => (∑ j ∈ Finset.range n, g j) x) atTop
      (𝓝 (∑' j, g j x)) := by
  refine (ae_restrict_iff' hD).2 (Eventually.of_forall fun x hx => ?_)
  obtain ⟨J, hJ⟩ := hfin x hx
  have ht : ∑' j, g j x = ∑ j ∈ Finset.range J, g j x :=
    tsum_eq_sum fun j hj => hJ j (by simpa using hj)
  rw [ht]
  refine tendsto_atTop_of_eventually_const (i₀ := J) fun n hn => ?_
  rw [Finset.sum_apply]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun j hj hj' => hJ j ?_).symm
  simpa using hj'

theorem aestronglyMeasurable_tsum_of_locFin {E : Type*} [NormedAddCommGroup E]
    {D : Set (Sp N)} (hD : MeasurableSet D) {g : ℕ → Sp N → E}
    (hg : ∀ j, AEStronglyMeasurable (g j) volume) (hfin : ∀ x ∈ D, ∃ J, ∀ j ≥ J, g j x = 0) :
    AEStronglyMeasurable (fun x => ∑' j, g j x) (volume.restrict D) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Finset.aestronglyMeasurable_sum _ fun j _ => hg j).restrict)
    (tendsto_partial_sum_of_locFin hD hfin)

/-- Countable triangle inequality for a sum which is locally finite on `D`. -/
theorem eLpNorm_tsum_le {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {D : Set (Sp N)} (hD : MeasurableSet D) {g : ℕ → Sp N → E}
    (hg : ∀ j, AEStronglyMeasurable (g j) volume)
    (hfin : ∀ x ∈ D, ∃ J, ∀ j ≥ J, g j x = 0) :
    eLpNorm (fun x => ∑' j, g j x) p (volume.restrict D) ≤ ∑' j, eLpNorm (g j) p volume := by
  have hlim : ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => (∑ j ∈ Finset.range n, g j) x) atTop
      (𝓝 (∑' j, g j x)) := by
    refine (ae_restrict_iff' hD).2 (Eventually.of_forall fun x hx => ?_)
    obtain ⟨J, hJ⟩ := hfin x hx
    have ht : ∑' j, g j x = ∑ j ∈ Finset.range J, g j x :=
      tsum_eq_sum fun j hj => hJ j (by simpa using hj)
    rw [ht]
    refine tendsto_atTop_of_eventually_const (i₀ := J) fun n hn => ?_
    rw [Finset.sum_apply]
    refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun j hj hj' => hJ j ?_).symm
    simpa using hj'
  calc eLpNorm (fun x => ∑' j, g j x) p (volume.restrict D)
      ≤ liminf (fun n => eLpNorm (∑ j ∈ Finset.range n, g j) p (volume.restrict D)) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun n => (Finset.aestronglyMeasurable_sum _ fun j _ => hg j).restrict) _ hlim
    _ ≤ ∑' j, eLpNorm (g j) p volume := by
        refine liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_)
        calc eLpNorm (∑ j ∈ Finset.range n, g j) p (volume.restrict D)
            ≤ eLpNorm (∑ j ∈ Finset.range n, g j) p volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ ≤ ∑ j ∈ Finset.range n, eLpNorm (g j) p volume :=
              eLpNorm_sum_le (fun j _ => hg j) hp
          _ ≤ _ := ENNReal.sum_le_tsum _

/-! ### Exhaustion and cut-offs -/

/-- An exhaustion `V₀ ⋐ V₁ ⋐ ⋯` of `D` with smooth cut-offs `θⱼ = 1` on `Vⱼ`,
`supp θⱼ ⊆ Vⱼ₊₁`, `0 ≤ θⱼ ≤ 1`. -/
theorem exists_exhaustion_cutoffs [NeZero N] {D : Set (Sp N)} (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ (V : ℕ → Set (Sp N)) (θ : ℕ → Sp N → ℝ),
      (∀ j, IsOpen (V j)) ∧ (∀ j, closure (V j) ⊆ V (j + 1)) ∧ (∀ j, V j ⊆ D) ∧
      (∀ x ∈ D, ∃ j, x ∈ V j) ∧ (∀ j, ContDiff ℝ (⊤ : ℕ∞) (θ j)) ∧
      (∀ j, IsCompact (tsupport (θ j))) ∧ (∀ j, tsupport (θ j) ⊆ V (j + 1)) ∧
      (∀ j, ∀ y ∈ V j, θ j y = 1) ∧ (∀ j y, 0 ≤ θ j y ∧ θ j y ≤ 1) := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hne : (Dᶜ).Nonempty := by
    rcases (Dᶜ).eq_empty_or_nonempty with h | h
    · rw [compl_empty_iff] at h
      exact absurd (h ▸ hDb) (NormedSpace.unbounded_univ ℝ (Sp N))
    · exact h
  set d : Sp N → ℝ := fun x => infDist x Dᶜ with hd
  have hdc : Continuous d := continuous_infDist_pt _
  have hdpos : ∀ x ∈ D, 0 < d x := fun x hx =>
    (hDo.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
  have hdD : ∀ x, 0 < d x → x ∈ D := fun x hx => by
    by_contra h
    have h0 : d x = 0 := infDist_zero_of_mem (by simpa using h)
    linarith
  set V : ℕ → Set (Sp N) := fun j => {x | 1 / ((j : ℝ) + 1) < d x} with hV
  have hcut : ∀ j : ℕ, ∃ θ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ IsCompact (tsupport θ) ∧
      tsupport θ ⊆ V (j + 1) ∧ (∀ y ∈ V j, θ y = 1) ∧ ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := by
    intro j
    set a : ℝ := 2 / (2 * (j : ℝ) + 3) with ha
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 / ((j : ℝ) + 1) := by
      rw [ha, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have ha2 : 1 / (((j + 1 : ℕ) : ℝ) + 1) < a := by
      push_cast
      rw [ha, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hs : IsClosed {x | d x ≤ a} := isClosed_le hdc continuous_const
    have ht : IsClosed {x | 1 / ((j : ℝ) + 1) ≤ d x} := isClosed_le continuous_const hdc
    have hdis : Disjoint {x | d x ≤ a} {x | 1 / ((j : ℝ) + 1) ≤ d x} :=
      Set.disjoint_left.2 fun x h1 h2 => by
        simp only [mem_setOf_eq] at h1 h2; linarith
    obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed
      (𝓘(ℝ, Sp N)) (n := (⊤ : ℕ∞)) hs ht hdis
    have hfcd : ContDiff ℝ (⊤ : ℕ∞) f := contMDiff_iff_contDiff.1 f.contMDiff
    have hsupp : tsupport f ⊆ {x | a ≤ d x} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hdc)
      by_contra h
      simp only [mem_setOf_eq, not_le] at h
      exact hx (hf0 h.le)
    refine ⟨f, hfcd, ?_, hsupp.trans fun x hx => ?_, fun y hy => hf1 (show 1 / ((j : ℝ) + 1) ≤ d y from le_of_lt hy), fun y =>
      ⟨(hf01 y).1, (hf01 y).2⟩⟩
    · refine IsCompact.of_isClosed_subset ?_ (isClosed_tsupport _) hsupp
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hdc) ?_
      exact hDb.subset fun x hx => hdD x (ha0.trans_le hx)
    · simp only [hV, mem_setOf_eq]; exact ha2.trans_le hx
  choose θ hθcd hθc hθs hθ1 hθ01 using hcut
  refine ⟨V, θ, fun j => isOpen_lt continuous_const hdc, fun j => ?_, fun j x hx =>
    hdD x ((by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)).trans hx), fun x hx => ?_,
    hθcd, hθc, hθs, hθ1, hθ01⟩
  · refine (closure_lt_subset_le continuous_const hdc).trans fun x hx => ?_
    simp only [hV, mem_setOf_eq] at hx ⊢
    refine lt_of_lt_of_le ?_ hx
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (hdpos x hx)
    exact ⟨j, hj⟩

/-! ### The density theorem -/

theorem sum_smulRight {ι : Type*} (s : Finset ι) (f : ι → Sp N →L[ℝ] ℝ) (x : Tgt m) :
    ∑ i ∈ s, (f i).smulRight x = (∑ i ∈ s, f i).smulRight x := by
  ext v; simp [ContinuousLinearMap.sum_apply, Finset.sum_mul]

set_option maxHeartbeats 4000000 in
/-- **Density of functions with locally constant gradient.** For an arbitrary bounded open set
`D`, every `u ∈ W^{1,p}(D;ℝᵐ)` is, for every `ε > 0`, `ε`-close in `W^{1,p}(D;ℝᵐ)` to a function
whose gradient is locally constant at almost every point of `D`. -/
theorem exists_locConstGrad_approx [NeZero N] {q : ℝ} [hP : Fact (1 ≤ ENNReal.ofReal q)]
    {D : Set (Sp N)} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (u : W1p N m (ENNReal.ofReal q) D) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : W1p N m (ENNReal.ofReal q) D, IsLocConstGrad v ∧
      eLpNorm (v.toFun - u.toFun) (ENNReal.ofReal q) (volume.restrict D) ≤ ENNReal.ofReal ε ∧
      eLpNorm (v.grad - u.grad) (ENNReal.ofReal q) (volume.restrict D) ≤ ENNReal.ofReal ε := by
  classical
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 hP.out
  have hDm : MeasurableSet D := hDo.measurableSet
  obtain ⟨V, θ, hVo, hVcl, hVD, hVcov, hθcd, hθc, hθs, hθ1, hθ01⟩ :=
    exists_exhaustion_cutoffs hDo hDb
  have hVsucc : ∀ j, V j ⊆ V (j + 1) := fun j => subset_closure.trans (hVcl j)
  have hVmono : Monotone V := monotone_nat_of_le_succ hVsucc
  -- the partition of unity `χₖ = θₖ₋₁ - θₖ₋₂` (with `θ₋₁ = θ₋₂ = 0`)
  set θ' : ℕ → Sp N → ℝ := fun k => if k = 0 then 0 else θ (k - 1) with hθ'
  set χ : ℕ → Sp N → ℝ := fun k y => θ' (k + 1) y - θ' k y with hχ
  have hθ'cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ' k) := fun k => by
    by_cases hk : k = 0
    · simp only [hθ', hk, if_true]; exact contDiff_const
    · simp only [hθ', hk, if_false]; exact hθcd _
  have hχcd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k) := fun k => (hθ'cd (k + 1)).sub (hθ'cd k)
  have hθ'succ : ∀ k, θ' (k + 1) = θ k := fun k => by simp [hθ']
  have hθle : ∀ j y, θ j y ≤ θ (j + 1) y := fun j y => by
    by_cases h : θ j y = 0
    · rw [h]; exact (hθ01 _ y).1
    · rw [hθ1 (j + 1) y (hθs j (subset_tsupport _ h))]; exact (hθ01 j y).2
  have hθ'le : ∀ k y, θ' k y ≤ θ' (k + 1) y := fun k y => by
    rcases k with _ | k
    · have h0 : θ' 0 y = 0 := by simp [hθ']
      rw [h0, hθ'succ]; exact (hθ01 0 y).1
    · rw [hθ'succ, hθ'succ]; exact hθle k y
  have hχ01 : ∀ k y, |χ k y| ≤ 1 := fun k y => by
    have h1 := hθ'le k y
    have h2 : θ' (k + 1) y ≤ 1 := by rw [hθ'succ]; exact (hθ01 k y).2
    have h3 : 0 ≤ θ' k y := by
      rcases k with _ | k
      · simp [hθ']
      · rw [hθ'succ]; exact (hθ01 k y).1
    rw [abs_le]; simp only [hχ]; constructor <;> linarith
  -- supports
  have hχsupp : ∀ k, tsupport (χ k) ⊆ tsupport (θ k) := fun k => by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    by_contra h
    have h0 : θ k y = 0 := image_eq_zero_of_notMem_tsupport h
    have h1 : θ' k y = 0 := by
      rcases k with _ | k
      · simp [hθ']
      · rw [hθ'succ]
        by_contra h1
        have hyV : y ∈ V (k + 1) := hθs k (subset_tsupport _ h1)
        rw [hθ1 _ y hyV] at h0; exact one_ne_zero h0
    exact hy (by simp only [hχ, hθ'succ, h0, h1, sub_zero])
  have hχc : ∀ k, IsCompact (tsupport (χ k)) := fun k =>
    (hθc k).of_isClosed_subset (isClosed_tsupport _) (hχsupp k)
  have hχD : ∀ k, tsupport (χ k) ⊆ D := fun k => (hχsupp k).trans ((hθs k).trans (hVD _))
  have hχzero : ∀ J k, J + 1 ≤ k → ∀ y ∈ V J, χ k y = 0 := fun J k hk y hy => by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    simp only [hχ, hθ'succ]
    rw [hθ1 (i + 1) y (hVmono (by omega) hy), hθ1 i y (hVmono (by omega) hy), sub_self]
  -- the open sets `Wₖ` containing the supports
  set W : ℕ → Set (Sp N) := fun k => D \ (if 3 ≤ k then closure (V (k - 3)) else ∅) with hW
  have hWo : ∀ k, IsOpen (W k) := fun k => by
    simp only [hW]; split_ifs
    · exact hDo.sdiff isClosed_closure
    · rw [diff_empty]; exact hDo
  have hχW : ∀ k, tsupport (χ k) ⊆ W k := fun k => by
    intro y hy
    refine ⟨hχD k hy, ?_⟩
    split_ifs with hk
    · intro hyc
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
      have hyV : y ∈ V (i + 1) := hVcl i (by simpa using hyc)
      -- `χ` vanishes on the open set `V (i + 1)`, hence `y ∉ tsupport (χ k)`
      have hloc : χ (i + 3) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(hVo (i + 1)).mem_nhds hyV] with z hz
        exact hχzero (i + 1) (i + 3) (by omega) z hz
      exact (notMem_tsupport_iff_eventuallyEq.2 hloc) hy
    · exact notMem_empty y
  have hWzero : ∀ J k, J + 3 ≤ k → V J ∩ W k = ∅ := fun J k hk => by
    ext y
    simp only [hW, mem_inter_iff, mem_diff, mem_empty_iff_false, iff_false, not_and]
    intro hyV _
    rw [if_pos (by omega)]
    intro h; exact h (subset_closure (hVmono (by omega) hyV))
  -- the pieces `χₖ u ∈ W^{1,p}_0`
  have hdχ : ∀ k, ∃ C, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (χ k) y‖ ≤ C := fun k => by
    obtain ⟨C, hC⟩ := ((hχcd k).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((show HasCompactSupport (χ k) from hχc k).fderiv (𝕜 := ℝ))
    exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩
  choose C hC0 hC using hdχ
  set pv : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N) := fun k =>
    ((fun y => χ k y • u.toFun y),
      (fun y => χ k y • u.grad y + (fderiv ℝ (χ k) y).smulRight (u.toFun y))) with hpv
  have hpvmem : ∀ k, pv k ∈ W1p0 (ENNReal.ofReal q) (tsupport (χ k)) := fun k =>
    cutoff_mem_W1p0 hDo hDb u.memLp u.memLp_grad u.weak (hχcd k) (hχD k)
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) (hχ01 k) (hC0 k) (hC k)
  -- the piecewise affine approximations
  have happrox := fun k => exists_Aff0_approx_W1p0 hq1 (hχc k) (hWo k) (hχW k) (hpvmem k)
    (ε := ε / 2 / 2 ^ k) (by positivity)
  choose W' hW'o hW'b hW'W hW'f a ha haf hag using happrox
  have hdata := fun k => Aff0.data (ha k)
  choose Ka np Vp ζ haL ha0 hVpo hVpW hVpd hVpf hVpc hVpd' using hdata
  -- local finiteness
  have hazero : ∀ J k, J + 3 ≤ k → ∀ y ∈ V J, a k y = 0 := fun J k hk y hy =>
    ha0 k y fun h => (hWzero J k hk).subset ⟨hy, hW'W k h⟩
  have hadzero : ∀ J k, J + 3 ≤ k → ∀ y ∈ V J, fderiv ℝ (a k) y = 0 := fun J k hk y hy => by
    have hloc : a k =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hVo J).mem_nhds hy] with z hz using hazero J k hk z hz
    rw [hloc.fderiv_eq, fderiv_const_apply]
  have hrange : ∀ n k, k ∉ Finset.range n → n ≤ k := fun n k hk => by
    simpa using hk
  set vf : Sp N → Tgt m := fun y => ∑' k, a k y with hvf_def
  set vg : Sp N → Mat m N := fun y => ∑' k, fderiv ℝ (a k) y with hvg_def
  have hvf : ∀ J, ∀ y ∈ V J, vf y = ∑ k ∈ Finset.range (J + 3), a k y := fun J y hy =>
    tsum_eq_sum fun k hk => hazero J k (hrange _ _ hk) y hy
  have hvg : ∀ J, ∀ y ∈ V J, vg y = ∑ k ∈ Finset.range (J + 3), fderiv ℝ (a k) y :=
    fun J y hy => tsum_eq_sum fun k hk => hadzero J k (hrange _ _ hk) y hy
  -- the partition of unity sums to `1`
  have hθ'0 : θ' 0 = 0 := by simp [hθ']
  have hsumχ : ∀ n y, ∑ k ∈ Finset.range n, χ k y = θ' n y := fun n y => by
    have h := Finset.sum_range_sub (fun k => θ' k y) n
    simp only [hθ'0, Pi.zero_apply, sub_zero] at h
    exact h
  have hsumdχ : ∀ n y, ∑ k ∈ Finset.range n, fderiv ℝ (χ k) y = fderiv ℝ (θ' n) y := fun n y => by
    have hk : ∀ k, fderiv ℝ (χ k) y = fderiv ℝ (θ' (k + 1)) y - fderiv ℝ (θ' k) y := fun k =>
      fderiv_fun_sub ((hθ'cd (k + 1)).differentiable (by simp) y)
        ((hθ'cd k).differentiable (by simp) y)
    simp_rw [hk]
    rw [Finset.sum_range_sub (fun k => fderiv ℝ (θ' k) y) n, hθ'0]
    simp
  have hθ'top : ∀ J, ∀ y ∈ V J, θ' (J + 3) y = 1 := fun J y hy => by
    rw [hθ'succ]; exact hθ1 _ y (hVmono (by omega) hy)
  have hθ'dtop : ∀ J, ∀ y ∈ V J, fderiv ℝ (θ' (J + 3)) y = 0 := fun J y hy => by
    have hloc : θ' (J + 3) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(hVo J).mem_nhds hy] with z hz using hθ'top J z hz
    rw [hloc.fderiv_eq, fderiv_const_apply]
  have huf : ∀ J, ∀ y ∈ V J, u.toFun y = ∑ k ∈ Finset.range (J + 3), (pv k).1 y := by
    intro J y hy
    simp only [hpv]
    rw [← Finset.sum_smul, hsumχ, hθ'top J y hy, one_smul]
  have hug : ∀ J, ∀ y ∈ V J, u.grad y = ∑ k ∈ Finset.range (J + 3), (pv k).2 y := by
    intro J y hy
    simp only [hpv]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsumχ, hθ'top J y hy, one_smul,
      sum_smulRight, hsumdχ, hθ'dtop J y hy, ContinuousLinearMap.zero_smulRight, add_zero]
  -- the errors are locally finite sums
  have herrf : ∀ y ∈ D, vf y - u.toFun y = ∑' k, (a k y - (pv k).1 y) := by
    intro y hyD
    obtain ⟨J, hJ⟩ := hVcov y hyD
    have hz : ∀ k ∉ Finset.range (J + 3), a k y - (pv k).1 y = 0 := fun k hk => by
      have h1 := hazero J k (hrange _ _ hk) y hJ
      have h2 := hχzero J k (by have := hrange _ _ hk; omega) y hJ
      simp [hpv, h1, h2]
    rw [tsum_eq_sum hz, Finset.sum_sub_distrib, hvf J y hJ, huf J y hJ]
  have herrg : ∀ y ∈ D, vg y - u.grad y = ∑' k, (fderiv ℝ (a k) y - (pv k).2 y) := by
    intro y hyD
    obtain ⟨J, hJ⟩ := hVcov y hyD
    have hz : ∀ k ∉ Finset.range (J + 3), fderiv ℝ (a k) y - (pv k).2 y = 0 := fun k hk => by
      have hk' := hrange _ _ hk
      have h1 := hadzero J k hk' y hJ
      have h2 := hχzero J k (by omega) y hJ
      have h3 : fderiv ℝ (χ k) y = 0 := by
        have hloc : χ k =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(hVo J).mem_nhds hJ] with z hz using hχzero J k (by omega) z hz
        rw [hloc.fderiv_eq, fderiv_const_apply]
      simp [hpv, h1, h2, h3]
    rw [tsum_eq_sum hz, Finset.sum_sub_distrib, hvg J y hJ, hug J y hJ]
  have hfin : ∀ y ∈ D, ∃ J', ∀ k ≥ J', a k y - (pv k).1 y = 0 := fun y hyD => by
    obtain ⟨J, hJ⟩ := hVcov y hyD
    refine ⟨J + 3, fun k hk => ?_⟩
    simp [hpv, hazero J k hk y hJ, hχzero J k (by omega) y hJ]
  have hfing : ∀ y ∈ D, ∃ J', ∀ k ≥ J', fderiv ℝ (a k) y - (pv k).2 y = 0 := fun y hyD => by
    obtain ⟨J, hJ⟩ := hVcov y hyD
    refine ⟨J + 3, fun k hk => ?_⟩
    have h3 : fderiv ℝ (χ k) y = 0 := by
      have hloc : χ k =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(hVo J).mem_nhds hJ] with z hz using hχzero J k (by omega) z hz
      rw [hloc.fderiv_eq, fderiv_const_apply]
    simp [hpv, hadzero J k hk y hJ, hχzero J k (by omega) y hJ, h3]
  have hgeo : ∑' k : ℕ, ENNReal.ofReal (ε / 2 / 2 ^ k) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (by simpa using (summable_geometric_two' ε)), tsum_geometric_two']
  have hq1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := hP.out
  have hEf : eLpNorm (fun y => vf y - u.toFun y) (ENNReal.ofReal q) (volume.restrict D) ≤
      ENNReal.ofReal ε := by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' hDm).2 (Eventually.of_forall herrf))]
    refine (eLpNorm_tsum_le hq1' hDm (fun k => ?_) hfin).trans ?_
    · exact (haL k).continuous.aestronglyMeasurable.sub (hpvmem k).2.1.1
    · exact (ENNReal.tsum_le_tsum fun k => haf k).trans hgeo.le
  have hEg : eLpNorm (fun y => vg y - u.grad y) (ENNReal.ofReal q) (volume.restrict D) ≤
      ENNReal.ofReal ε := by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' hDm).2 (Eventually.of_forall herrg))]
    refine (eLpNorm_tsum_le (E := Mat m N) hq1' hDm (fun k => ?_) hfing).trans ?_
    · exact (measurable_fderiv ℝ (a k)).aestronglyMeasurable.sub (hpvmem k).2.2.1.1
    · exact (ENNReal.tsum_le_tsum fun k => hag k).trans hgeo.le
  -- the approximant
  have hfa : ∀ y ∈ D, ∃ J', ∀ k ≥ J', a k y = 0 := fun y hyD => by
    obtain ⟨J, hJ⟩ := hVcov y hyD
    exact ⟨J + 3, fun k hk => hazero J k hk y hJ⟩
  have hfad : ∀ y ∈ D, ∃ J', ∀ k ≥ J', fderiv ℝ (a k) y = 0 := fun y hyD => by
    obtain ⟨J, hJ⟩ := hVcov y hyD
    exact ⟨J + 3, fun k hk => hadzero J k hk y hJ⟩
  have hvfm : AEStronglyMeasurable vf (volume.restrict D) :=
    aestronglyMeasurable_tsum_of_locFin hDm (fun k => (haL k).continuous.aestronglyMeasurable) hfa
  have hvgm : AEStronglyMeasurable vg (volume.restrict D) :=
    aestronglyMeasurable_tsum_of_locFin (E := Mat m N) hDm
      (fun k => (measurable_fderiv ℝ (a k)).aestronglyMeasurable) hfad
  have hdf : MemLp (fun y => vf y - u.toFun y) (ENNReal.ofReal q) (volume.restrict D) :=
    ⟨hvfm.sub u.memLp.1, hEf.trans_lt ENNReal.ofReal_lt_top⟩
  have hdg : MemLp (fun y => vg y - u.grad y) (ENNReal.ofReal q) (volume.restrict D) :=
    ⟨hvgm.sub u.memLp_grad.1, hEg.trans_lt ENNReal.ofReal_lt_top⟩
  have hvfLp : MemLp vf (ENNReal.ofReal q) (volume.restrict D) := by
    have h := memLp_add' hdf u.memLp
    have he : vf = (fun y => vf y - u.toFun y) + u.toFun := by funext y; simp
    rw [he]; exact h
  have hvgLp : MemLp vg (ENNReal.ofReal q) (volume.restrict D) := by
    have h := memLp_add' hdg u.memLp_grad
    have he : vg = (fun y => vg y - u.grad y) + u.grad := by funext y; simp
    rw [he]; exact h
  have hweak : HasWeakGrad D vf vg := by
    refine hasWeakGrad_of_local fun ψ _ hcs hsub => ?_
    obtain ⟨J, hJ⟩ := IsCompact.elim_directed_cover hcs V hVo
      (fun y hy => mem_iUnion.2 (hVcov y (hsub hy))) hVmono.directed_le
    have hL := lipschitzWith_sum_range haL (J + 3)
    refine ⟨fun y => ∑ k ∈ Finset.range (J + 3), a k y, _, hL.hasWeakGrad univ,
      fun y hy => hvf J y (hJ hy), ?_⟩
    have hdiff : ∀ᵐ y ∂volume, ∀ k, DifferentiableAt ℝ (a k) y :=
      ae_all_iff.2 fun k => (haL k).ae_differentiableAt
    filter_upwards [hdiff] with y hy hyK
    rw [hvg J y (hJ hyK), fderiv_fun_sum fun k _ => hy k]
  let v : W1p N m (ENNReal.ofReal q) D :=
    { toFun := vf, grad := vg, memLp := hvfLp, memLp_grad := hvgLp, weak := hweak }
  -- the gradient of `v` is locally constant a.e.
  set B : Set (Sp N) := ⋃ k, (frontier (W' k) ∪ (W' k \ ⋃ i, Vp k i) ∪
    ⋃ i, (W' k ∩ frontier (Vp k i))) with hB
  have hBnull : volume B = 0 := measure_iUnion_null fun k =>
    measure_union_null (measure_union_null (hW'f k) (hVpc k)) (measure_iUnion_null (hVpf k))
  have hLC : IsLocConstGrad v := by
    refine measure_mono_null (fun x hx => ?_) hBnull
    obtain ⟨hxD, hxE⟩ := hx
    by_contra hxB
    apply hxE
    obtain ⟨J, hJ⟩ := hVcov x hxD
    have hc : ∀ k, ∃ c : Mat m N, ∀ᶠ y in 𝓝 x, fderiv ℝ (a k) y = c := by
      intro k
      have hxk : x ∉ frontier (W' k) ∪ (W' k \ ⋃ i, Vp k i) ∪ ⋃ i, (W' k ∩ frontier (Vp k i)) :=
        fun h => hxB (mem_iUnion.2 ⟨k, h⟩)
      by_cases hxW : x ∈ W' k
      · have hxV : x ∈ ⋃ i, Vp k i := by
          by_contra h; exact hxk (Or.inl (Or.inr ⟨hxW, h⟩))
        obtain ⟨i, hi⟩ := mem_iUnion.1 hxV
        refine ⟨ζ k i, ?_⟩
        filter_upwards [(hVpo k i).mem_nhds hi] with y hy using (hVpd' k i y hy).fderiv
      · have hxf : x ∉ frontier (W' k) := fun h => hxk (Or.inl (Or.inl h))
        have hxc : x ∈ (closure (W' k))ᶜ := fun h => by
          rw [closure_eq_self_union_frontier] at h; exact h.elim hxW hxf
        refine ⟨0, ?_⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
        have hloc : a k =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
          exact ha0 k z fun h => hz (subset_closure h)
        rw [hloc.fderiv_eq, fderiv_const_apply]
    choose c hc using hc
    have hev : ∀ᶠ y in 𝓝 x, y ∈ V J ∧ ∀ k ∈ Finset.range (J + 3), fderiv ℝ (a k) y = c k :=
      ((hVo J).eventually_mem hJ).and ((eventually_all_finset _).2 fun k _ => hc k)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨r, hr, ∑ k ∈ Finset.range (J + 3), c k, fun y hy => hVD J (hball y hy).1,
      Eventually.of_forall fun y hy => ?_⟩
    show vg y = _
    rw [hvg J y (hball y hy).1]
    exact Finset.sum_congr rfl fun k hk => (hball y hy).2 k hk
  exact ⟨v, hLC, hEf, hEg⟩

end StochHomog
