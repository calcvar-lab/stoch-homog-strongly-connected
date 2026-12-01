import StochHomog.CellExtension
import StochHomog.CellOperator
import StochHomog.LpDiff
import Homogenization.AffSobolev

/-!
# Proof of the cited result `CitedBiLipComposition` (bi-Lipschitz changes of variables in `W^{1,p}`)

For `Φ` `L`-bi-Lipschitz on the open set `U`, `Φ(U) = V`, and `f ∈ W^{1,p}(V;ℝᵐ)`, `1 ≤ p < ∞`:
`f ∘ Φ ∈ W^{1,p}(U;ℝᵐ)` with `∇(f ∘ Φ) = ∇f(Φ) ∘ ∇Φ` a.e. and the two estimates
(`citedBiLipComposition`).

* **Change of variables inequality** (`map_le_of_biLipOn`): `Φ_*(𝓛ᴺ⌊s) ≤ Lᴺ 𝓛ᴺ⌊Φ(s)`, since the
  inverse of `Φ` is `L`-Lipschitz on `Φ(s)` and `𝓛ᴺ = 𝓗ᴺ` for the sup norm
  (`hausdorffMeasure_pi_real`, `LipschitzOnWith.hausdorffMeasure_image_le`);
* **chain rule** for `f` smooth (Rademacher for `Φ`, Lipschitz extension `LipschitzOnWith.extend_pi`
  and the library's `LipschitzWith.hasWeakGrad`);
* **general `f`**: local mollification of `f` near `Φ(supp ψ)` and passage to the limit with the
  change of variables inequality.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Convolution

namespace StochHomog

open Homogenization

variable {N m : ℕ}

section Geometry

variable {Φ : Sp N → Sp N} {s : Set (Sp N)} {L : ℝ}

theorem BiLipOn.lipschitzOnWith_toNNReal (h : BiLipOn Φ s L) : LipschitzOnWith (Real.toNNReal L) Φ s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    (h x hx y hy).2.trans (by gcongr; exact Real.le_coe_toNNReal L)

theorem BiLipOn.injOn (h : BiLipOn Φ s L) : InjOn Φ s := fun x hx y hy hxy => by
  have := (h x hx y hy).1
  rw [hxy, dist_self, mul_zero] at this
  exact dist_le_zero.1 this

/-- The inverse of `Φ` on `Φ(s)` is `L`-Lipschitz. -/
theorem BiLipOn.lipschitzOnWith_invFunOn (h : BiLipOn Φ s L) :
    LipschitzOnWith (Real.toNNReal L) (invFunOn Φ s) (Φ '' s) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
  have h1 := invFunOn_mem hy
  have h2 := invFunOn_mem hy'
  have e1 : Φ (invFunOn Φ s y) = y := invFunOn_eq hy
  have e2 : Φ (invFunOn Φ s y') = y' := invFunOn_eq hy'
  have := (h _ h1 _ h2).1
  rw [e1, e2] at this
  exact this.trans (by gcongr; exact Real.le_coe_toNNReal L)

/-- `s ∩ Φ⁻¹(B) = Φ⁻¹|_{Φ(s)}(Φ(s) ∩ B)`. -/
theorem BiLipOn.inter_preimage_eq (h : BiLipOn Φ s L) (B : Set (Sp N)) :
    s ∩ Φ ⁻¹' B = invFunOn Φ s '' (Φ '' s ∩ B) := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    exact ⟨Φ x, ⟨⟨x, hx, rfl⟩, hxB⟩, h.injOn.leftInvOn_invFunOn hx⟩
  · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
    exact ⟨invFunOn_mem hy, by rw [mem_preimage, invFunOn_eq hy]; exact hyB⟩

/-- `𝓛ᴺ(s ∩ Φ⁻¹(B)) ≤ Lᴺ 𝓛ᴺ(Φ(s) ∩ B)`. -/
theorem BiLipOn.volume_inter_preimage_le (h : BiLipOn Φ s L) (hL : 0 ≤ L) (B : Set (Sp N)) :
    volume (s ∩ Φ ⁻¹' B) ≤ ENNReal.ofReal (L ^ N) * volume (Φ '' s ∩ B) := by
  have hH : (μH[(N : ℝ)] : Measure (Sp N)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin N))
  rw [h.inter_preimage_eq B, ← hH]
  refine ((h.lipschitzOnWith_invFunOn.mono inter_subset_left).hausdorffMeasure_image_le
    (Nat.cast_nonneg N)).trans (le_of_eq ?_)
  congr 1
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow hL]
  rfl

theorem BiLipOn.aemeasurable (h : BiLipOn Φ s L) (hs : MeasurableSet s) :
    AEMeasurable Φ (volume.restrict s) :=
  h.lipschitzOnWith_toNNReal.continuousOn.aemeasurable hs

/-- **Change of variables inequality**: `Φ_*(𝓛ᴺ⌊s) ≤ Lᴺ 𝓛ᴺ⌊Φ(s)`. -/
theorem BiLipOn.map_le (h : BiLipOn Φ s L) (hL : 0 ≤ L) (hs : MeasurableSet s) :
    Measure.map Φ (volume.restrict s) ≤ ENNReal.ofReal (L ^ N) • volume.restrict (Φ '' s) := by
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.map_apply_of_aemeasurable (h.aemeasurable hs) hB, Measure.restrict_apply' hs,
    Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul, inter_comm, inter_comm B]
  exact h.volume_inter_preimage_le hL B

theorem BiLipOn.map_ac (h : BiLipOn Φ s L) (hL : 0 ≤ L) (hs : MeasurableSet s) :
    Measure.map Φ (volume.restrict s) ≪ volume.restrict (Φ '' s) :=
  Measure.absolutelyContinuous_of_le_smul (h.map_le hL hs)

/-- `∫_s F(Φ) ≤ Lᴺ ∫_{Φ(s)} F`. -/
theorem BiLipOn.lintegral_comp_le (h : BiLipOn Φ s L) (hL : 0 ≤ L) (hs : MeasurableSet s)
    {F : Sp N → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict (Φ '' s))) :
    ∫⁻ x in s, F (Φ x) ≤ ENNReal.ofReal (L ^ N) * ∫⁻ y in Φ '' s, F y := by
  rw [← lintegral_map' (hF.mono_ac (h.map_ac hL hs)) (h.aemeasurable hs)]
  refine (lintegral_mono' (h.map_le hL hs) le_rfl).trans (le_of_eq ?_)
  rw [lintegral_smul_measure, smul_eq_mul]

/-- Null sets of `Φ(s)` pull back to null sets of `s`. -/
theorem BiLipOn.ae_comp (h : BiLipOn Φ s L) (hL : 0 ≤ L) (hs : MeasurableSet s)
    {P : Sp N → Prop} (hP : ∀ᵐ y ∂(volume.restrict (Φ '' s)), P y) :
    ∀ᵐ x ∂(volume.restrict s), P (Φ x) :=
  ae_of_ae_map (h.aemeasurable hs) ((h.map_ac hL hs).ae_le hP)

theorem BiLipOn.aestronglyMeasurable_comp {E : Type*} [NormedAddCommGroup E]
    (h : BiLipOn Φ s L) (hL : 0 ≤ L) (hs : MeasurableSet s) {f : Sp N → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Φ '' s))) :
    AEStronglyMeasurable (fun x => f (Φ x)) (volume.restrict s) :=
  (hf.mono_ac (h.map_ac hL hs)).comp_aemeasurable (h.aemeasurable hs)

/-- `‖f ∘ Φ‖_{Lᵖ(s)} ≤ L^{N/p} ‖f‖_{Lᵖ(Φ(s))}`. -/
theorem BiLipOn.eLpNorm_comp_le {E : Type*} [NormedAddCommGroup E] (h : BiLipOn Φ s L)
    (hL : 0 ≤ L) (hs : MeasurableSet s) {f : Sp N → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Φ '' s))) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) :
    eLpNorm (fun x => f (Φ x)) p (volume.restrict s) ≤
      ENNReal.ofReal L ^ (N / p.toReal) * eLpNorm f p (volume.restrict (Φ '' s)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  have hle := h.lintegral_comp_le hL hs (F := fun y => ‖f y‖ₑ ^ p.toReal)
    (hf.enorm.pow_const _)
  calc (∫⁻ x in s, ‖f (Φ x)‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (L ^ N) * ∫⁻ y in Φ '' s, ‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_pow hL,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 2
        ring

end Geometry

/-- A `C¹` function is Lipschitz on every bounded set. -/
theorem exists_lipschitzOnWith_of_contDiff_of_isBounded {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f)
    {B : Set (Sp N)} (hB : Bornology.IsBounded B) : ∃ C : ℝ≥0, LipschitzOnWith C f B := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sp N) R) (hf.locallyLipschitz.locallyLipschitzOn (s := closedBall 0 R))
  exact ⟨C, hC.mono hR⟩

/-- `fderiv ψ = 0` off `tsupport ψ`. -/
theorem fderiv_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : Sp N → E} {y : Sp N} (hy : y ∉ tsupport ψ) : fderiv ℝ ψ y = 0 := by
  have hev : ψ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- **Chain rule, smooth case**: for `f` of class `C¹` and `Φ` bi-Lipschitz on the open set `U`,
`f ∘ Φ` has weak gradient `∇f(Φ) ∘ ∇Φ` on `U`. -/
theorem hasWeakGrad_comp_of_contDiff {U : Set (Sp N)} (hU : IsOpen U) {Φ : Sp N → Sp N} {L : ℝ}
    (hΦ : BiLipOn Φ U L) {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) :
    HasWeakGrad U (fun x => f (Φ x)) (fun x => (fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x)) := by
  intro ψ hψ hcs hsub v
  obtain ⟨ε, hε, hεU⟩ := hcs.isCompact.exists_cthickening_subset_open hU hsub
  set U' := thickening (ε / 2) (tsupport ψ)
  have hU'o : IsOpen U' := isOpen_thickening
  have hU'U : U' ⊆ U := (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith) _).trans hεU)
  have hKU' : tsupport ψ ⊆ U' := self_subset_thickening (by linarith) _
  have hU'b : Bornology.IsBounded U' := hcs.isCompact.isBounded.thickening
  -- `Φ(U')` is bounded
  obtain ⟨Φe, hΦe, hΦeq⟩ := (hΦ.lipschitzOnWith_toNNReal.mono hU'U).extend_pi
  have hΦb : Bornology.IsBounded (Φ '' U') := by
    rw [hΦeq.image_eq]; exact hΦe.isBounded_image hU'b
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_contDiff_of_isBounded hf hΦb
  have hcomp : LipschitzOnWith (C * Real.toNNReal L) (fun x => f (Φ x)) U' :=
    hC.comp (hΦ.lipschitzOnWith_toNNReal.mono hU'U) (mapsTo_image Φ U')
  obtain ⟨H, hH, hHeq⟩ := hcomp.extend_pi
  have hweak := LipschitzWith.hasWeakGrad hH U' ψ hψ hcs hKU' v
  -- the left-hand sides
  have hl : ∫ y, fderiv ℝ ψ y v • f (Φ y) = ∫ y, fderiv ℝ ψ y v • H y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · show fderiv ℝ ψ y v • f (Φ y) = fderiv ℝ ψ y v • H y
      rw [← hHeq (hKU' hy)]
    · simp [fderiv_eq_zero_of_notMem_tsupport hy]
  -- the right-hand sides
  have hdiff := hΦ.lipschitzOnWith_toNNReal.ae_differentiableWithinAt_of_mem (μ := volume)
  have hr : ∫ y, ψ y • ((fderiv ℝ f (Φ y)).comp (fderiv ℝ Φ y)) v = ∫ y, ψ y • fderiv ℝ H y v := by
    refine integral_congr_ae ?_
    filter_upwards [hdiff] with y hy
    by_cases hyK : y ∈ tsupport ψ
    · have hyU := hU'U (hKU' hyK)
      have hΦd : DifferentiableAt ℝ Φ y := (hy hyU).differentiableAt (hU.mem_nhds hyU)
      have hloc : (fun x => f (Φ x)) =ᶠ[𝓝 y] H := by
        filter_upwards [hU'o.mem_nhds (hKU' hyK)] with z hz using hHeq hz
      rw [← hloc.fderiv_eq, show (fun x => f (Φ x)) = f ∘ Φ from rfl,
        fderiv_comp y ((hf.differentiable one_ne_zero) (Φ y)) hΦd]
    · simp [image_eq_zero_of_notMem_tsupport hyK]
  rw [hl, hr, hweak]


section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set (Sp N)} {Φ : Sp N → Sp N} {L : ℝ} {T : Sp N → E →L[ℝ] Tgt m} {A : ℝ}

/-- `∫ ‖T(y) H(Φ(y))‖ ≤ A Lᴺ |Φ(K)|^{1-1/q} ‖H‖_{L^q}` when `T` is bounded by `A` and vanishes off
the compact `K`. -/
theorem lintegral_clm_comp_le (hK : IsCompact K) (hΦ : BiLipOn Φ K L) (hL : 0 ≤ L)
    (hTb : ∀ y, ‖T y‖ ≤ A) (hT0 : ∀ y ∉ K, T y = 0) {q : ℝ} (hq : 1 ≤ q) {H : Sp N → E}
    (hH : AEStronglyMeasurable H volume) :
    ∫⁻ y, ‖T y (H (Φ y))‖ₑ ≤ ENNReal.ofReal A * (ENNReal.ofReal (L ^ N) *
      (eLpNorm H (ENNReal.ofReal q) volume *
        volume.restrict (Φ '' K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal))) := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hpt : ∀ y, ‖T y (H (Φ y))‖ₑ ≤ K.indicator (fun y => ENNReal.ofReal A * ‖H (Φ y)‖ₑ) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (le_trans (norm_nonneg _) (hTb y))]
      exact ENNReal.ofReal_le_ofReal ((T y).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hTb y) (norm_nonneg _)))
    · rw [indicator_of_notMem hy, hT0 y hy]; simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator hKm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  refine (hΦ.lintegral_comp_le hL hKm (F := fun y => ‖H y‖ₑ) hH.enorm.restrict).trans ?_
  gcongr
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
    hH.restrict).trans ?_
  gcongr
  exact Measure.restrict_le_self

theorem integrable_clm_comp (hK : IsCompact K) (hΦ : BiLipOn Φ K L) (hL : 0 ≤ L)
    (hTm : AEStronglyMeasurable T volume) (hTb : ∀ y, ‖T y‖ ≤ A) (hT0 : ∀ y ∉ K, T y = 0)
    {q : ℝ} (hq : 1 ≤ q) {H : Sp N → E} (hH : MemLp H (ENNReal.ofReal q) volume) :
    Integrable (fun y => T y (H (Φ y))) volume := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hfin : volume (Φ '' K) ≠ ⊤ :=
    (hK.image_of_continuousOn hΦ.lipschitzOnWith_toNNReal.continuousOn).measure_lt_top.ne
  refine ⟨?_, ?_⟩
  · have heq : (fun y => T y (H (Φ y))) = K.indicator fun y => T y (H (Φ y)) := by
      funext y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hT0 y hy, zero_apply]
    rw [heq, aestronglyMeasurable_indicator_iff hKm]
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hTm.restrict.prodMk (hΦ.aestronglyMeasurable_comp hL hKm hH.1.restrict))
  · refine lt_of_le_of_lt (lintegral_clm_comp_le hK hΦ hL hTb hT0 hq hH.1) ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hH.2 ?_))
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_lt_top_of_nonneg (by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)]
      have : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
      linarith) hfin

/-- **Passage to the limit**: `∫ T(y) Fₙ(Φ(y)) → ∫ T(y) F₀(Φ(y))` when `Fₙ → F₀` in `L^q`. -/
theorem tendsto_integral_clm_comp (hK : IsCompact K) (hΦ : BiLipOn Φ K L) (hL : 0 ≤ L)
    (hTm : AEStronglyMeasurable T volume) (hTb : ∀ y, ‖T y‖ ≤ A) (hT0 : ∀ y ∉ K, T y = 0)
    {q : ℝ} (hq : 1 ≤ q) {F : ℕ → Sp N → E} {F₀ : Sp N → E}
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hF : ∀ᶠ n in atTop, MemLp (F n) (ENNReal.ofReal q) volume)
    (hF₀ : MemLp F₀ (ENNReal.ofReal q) volume)
    (hconv : Tendsto (fun n => eLpNorm (F n - F₀) (ENNReal.ofReal q) volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, T y (F n (Φ y))) atTop (𝓝 (∫ y, T y (F₀ (Φ y)))) := by
  refine tendsto_integral_of_L1 _
    (integrable_clm_comp hK hΦ hL hTm hTb hT0 hq hF₀).aestronglyMeasurable
    (hF.mono fun n hn => integrable_clm_comp hK hΦ hL hTm hTb hT0 hq hn) ?_
  set c : ℝ≥0∞ := ENNReal.ofReal A * (ENNReal.ofReal (L ^ N) *
    volume.restrict (Φ '' K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal))
  have hc : c ≠ ⊤ := by
    have hfin : volume (Φ '' K) ≠ ⊤ :=
      (hK.image_of_continuousOn hΦ.lipschitzOnWith_toNNReal.continuousOn).measure_lt_top.ne
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)]
      have : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
      linarith) hfin
  have hlim : Tendsto (fun n => c * eLpNorm (F n - F₀) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have h := lintegral_clm_comp_le hK hΦ hL hTb hT0 hq ((hFm n).sub hF₀.1)
  calc ∫⁻ y, ‖T y (F n (Φ y)) - T y (F₀ (Φ y))‖ₑ = ∫⁻ y, ‖T y ((F n - F₀) (Φ y))‖ₑ := by
        simp [map_sub]
    _ ≤ _ := h
    _ = c * eLpNorm (F n - F₀) (ENNReal.ofReal q) volume := by simp only [c]; ring

end Limit

/-- If `‖Fₙ - F‖_{L^q} → 0`, `F ∈ L^q` and `Fₙ` is a.e. strongly measurable, then eventually
`Fₙ ∈ L^q`. -/
theorem eventually_memLp_of_tendsto {E : Type*} [NormedAddCommGroup E] {F : ℕ → Sp N → E}
    {F₀ : Sp N → E} {q : ℝ≥0∞} (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hF₀ : MemLp F₀ q volume) (hconv : Tendsto (fun n => eLpNorm (F n - F₀) q volume) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (F n) q volume := by
  filter_upwards [hconv.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn
  have h : MemLp (F n - F₀) q volume := ⟨(hFm n).sub hF₀.1, hn⟩
  simpa using h.add hF₀

/-- **Bi-Lipschitz changes of variables in `W^{1,p}`**: the cited result
`CitedBiLipComposition` holds for `1 ≤ p < ∞`. -/
theorem citedBiLipComposition {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    CitedBiLipComposition N m p := by
  intro U V Φ L hU hV hL hΦ himg f
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set q := p.toReal
  have hq : 1 ≤ q := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  have hL0 : 0 ≤ L := by linarith
  have hUm : MeasurableSet U := hU.measurableSet
  have hfV : AEStronglyMeasurable f.toFun (volume.restrict (Φ '' U)) := by
    rw [himg]; exact f.memLp.1
  have hgV : AEStronglyMeasurable f.grad (volume.restrict (Φ '' U)) := by
    rw [himg]; exact f.memLp_grad.1
  set g₀ : Sp N → Tgt m := fun x => f.toFun (Φ x)
  set G : Sp N → Mat m N := fun x => (f.grad (Φ x)).comp (fderiv ℝ Φ x)
  -- the estimates
  have hb1 : eLpNorm g₀ p (volume.restrict U) ≤
      ENNReal.ofReal L ^ (N / q) * eLpNorm f.toFun p (volume.restrict V) := by
    have h := hΦ.eLpNorm_comp_le hL0 hUm hfV hp0 hp
    rwa [himg] at h
  have hb1' : eLpNorm (fun x => f.grad (Φ x)) p (volume.restrict U) ≤
      ENNReal.ofReal L ^ (N / q) * eLpNorm f.grad p (volume.restrict V) := by
    have h := hΦ.eLpNorm_comp_le hL0 hUm hgV hp0 hp
    rwa [himg] at h
  have hDΦ : ∀ x ∈ U, ‖fderiv ℝ Φ x‖ ≤ L := fun x hx => by
    have := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hΦ.lipschitzOnWith_toNNReal
    rwa [Real.coe_toNNReal L hL0] at this
  have hGm : AEStronglyMeasurable G (volume.restrict U) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((hΦ.aestronglyMeasurable_comp hL0 hUm hgV).prodMk
        (measurable_fderiv ℝ Φ).aestronglyMeasurable)
  have hb2 : eLpNorm G p (volume.restrict U) ≤
      ENNReal.ofReal L ^ (1 + N / q) * eLpNorm f.grad p (volume.restrict V) := by
    have h : eLpNorm G p (volume.restrict U) ≤
        Real.toNNReal L • eLpNorm (fun x => f.grad (Φ x)) p (volume.restrict U) := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ p
      filter_upwards [ae_restrict_mem hUm] with x hx
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, Real.coe_toNNReal L hL0]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hDΦ x hx) (norm_nonneg _))
    refine h.trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top, ENNReal.rpow_one, mul_assoc]
    exact mul_le_mul' (le_of_eq rfl) hb1'
  have hmem1 : MemLp g₀ p (volume.restrict U) :=
    ⟨hΦ.aestronglyMeasurable_comp hL0 hUm hfV, lt_of_le_of_lt hb1 (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) f.memLp.2)⟩
  have hmem2 : MemLp G p (volume.restrict U) :=
    ⟨hGm, lt_of_le_of_lt hb2 (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) f.memLp_grad.2)⟩
  refine ⟨⟨g₀, G, hmem1, hmem2, ?_⟩, fun x _ => rfl, hb1, hb2⟩
  -- the weak gradient
  intro ψ hψ hcs hsub v
  set K := tsupport ψ
  have hKc : IsCompact K := hcs
  have hΦK : BiLipOn Φ K L := hΦ.mono hsub
  have hΦKV : Φ '' K ⊆ V := himg ▸ image_mono hsub
  have hΦKc : IsCompact (Φ '' K) := hKc.image_of_continuousOn hΦK.lipschitzOnWith_toNNReal.continuousOn
  obtain ⟨δ, hδ, hδV⟩ := hΦKc.exists_cthickening_subset_open hV hΦKV
  have hVm : MeasurableSet V := hV.measurableSet
  have hfI : MemLp (V.indicator f.toFun) (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := f.toFun) hVm).2 f.memLp
  have hgI : MemLp (V.indicator f.grad) (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := f.grad) hVm).2 f.memLp_grad
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [hpq]; exact hp1
  have hfl : LocallyIntegrable (V.indicator f.toFun) volume := hfI.locallyIntegrable hp1'
  have hgl : LocallyIntegrable (V.indicator f.grad) volume := hgI.locallyIntegrable hp1'
  have hweakV : HasWeakGrad V (V.indicator f.toFun) (V.indicator f.grad) := f.weak.indicator
  set η : ℕ → ContDiffBump (0 : Sp N) := fun n =>
    halfBump (show 0 < δ / ((n : ℝ) + 2) by positivity)
  have hrOut : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrδ : ∀ n, (η n).rOut ≤ δ := fun n => by
    change δ / ((n : ℝ) + 2) ≤ δ
    rw [div_le_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set fn : ℕ → Sp N → Tgt m := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V.indicator f.toFun
  set vn : ℕ → Sp N → Mat m N := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V.indicator f.grad
  have hfn : ∀ n, ContDiff ℝ 1 (fn n) := fun n =>
    (η n).hasCompactSupport_normed.contDiff_convolution_left _ (η n).contDiff_normed hfl
  have hvnc : ∀ n, Continuous (vn n) := fun n =>
    (η n).hasCompactSupport_normed.continuous_convolution_left _ (η n).continuous_normed hgl
  have hder : ∀ n, ∀ y ∈ K, fderiv ℝ (fn n) (Φ y) = vn n (Φ y) := fun n y hy =>
    fderiv_convolution_eq_convolution_grad_local (φg := (V.indicator f.toFun, V.indicator f.grad))
      hfl hgl hweakV (η n) ((closedBall_subset_cthickening (mem_image_of_mem Φ hy) _).trans
        ((cthickening_mono (hrδ n) _).trans hδV))
  have hconvf : Tendsto (fun n => eLpNorm (fn n - V.indicator f.toFun) (ENNReal.ofReal q) volume)
      atTop (𝓝 0) := tendsto_eLpNorm_bump_convolution_sub hq hfI hrOut
  have hconvg : Tendsto (fun n => eLpNorm (vn n - V.indicator f.grad) (ENNReal.ofReal q) volume)
      atTop (𝓝 0) := tendsto_eLpNorm_bump_convolution_sub hq hgI hrOut
  -- the identity for the mollified functions
  have hid : ∀ n, ∫ y, fderiv ℝ ψ y v • fn n (Φ y) = -∫ y, ψ y • vn n (Φ y) (fderiv ℝ Φ y v) := by
    intro n
    rw [hasWeakGrad_comp_of_contDiff hU hΦ (hfn n) ψ hψ hcs hsub v]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · show ψ y • ((fderiv ℝ (fn n) (Φ y)).comp (fderiv ℝ Φ y)) v = ψ y • vn n (Φ y) (fderiv ℝ Φ y v)
      rw [hder n y hy]; rfl
    · show ψ y • ((fderiv ℝ (fn n) (Φ y)).comp (fderiv ℝ Φ y)) v = ψ y • vn n (Φ y) (fderiv ℝ Φ y v)
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  -- the left-hand side
  have hψdc : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C₁, hC₁⟩ := hψdc.bounded_above_of_compact_support (hcs.fderiv_apply (𝕜 := ℝ) v)
  set T₁ : Sp N → Tgt m →L[ℝ] Tgt m := fun y => fderiv ℝ ψ y v • ContinuousLinearMap.id ℝ (Tgt m)
  have hT₁b : ∀ y, ‖T₁ y‖ ≤ C₁ := fun y => by
    show ‖fderiv ℝ ψ y v • ContinuousLinearMap.id ℝ (Tgt m)‖ ≤ C₁
    rw [norm_smul]
    exact (mul_le_mul (hC₁ y) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) ((norm_nonneg _).trans (hC₁ y))).trans_eq (mul_one _)
  have hT₁0 : ∀ y ∉ K, T₁ y = 0 := fun y hy => by
    simp [T₁, fderiv_eq_zero_of_notMem_tsupport hy]
  have hT₁m : AEStronglyMeasurable T₁ volume :=
    (hψdc.smul continuous_const).aestronglyMeasurable
  have hlimL := tendsto_integral_clm_comp hKc hΦK hL0 hT₁m hT₁b hT₁0 hq
    (fun n => (hfn n).continuous.aestronglyMeasurable)
    (eventually_memLp_of_tendsto (fun n => (hfn n).continuous.aestronglyMeasurable) hfI hconvf)
    hfI hconvf
  -- the right-hand side
  obtain ⟨C₂, hC₂⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  set T₂ : Sp N → Mat m N →L[ℝ] Tgt m := fun y =>
    ψ y • ContinuousLinearMap.apply ℝ (Tgt m) (fderiv ℝ Φ y v)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hT₂b : ∀ y, ‖T₂ y‖ ≤ C₂ * (L * ‖v‖) := fun y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    show ‖ψ y • A (fderiv ℝ Φ y v)‖ ≤ C₂ * (L * ‖v‖) * ‖A‖
    by_cases hy : y ∈ K
    · rw [norm_smul]
      have h1 : ‖A (fderiv ℝ Φ y v)‖ ≤ ‖A‖ * (L * ‖v‖) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((fderiv ℝ Φ y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hDΦ y (hsub hy)) (norm_nonneg _))) (norm_nonneg _))
      calc ‖ψ y‖ * ‖A (fderiv ℝ Φ y v)‖ ≤ C₂ * (‖A‖ * (L * ‖v‖)) :=
            mul_le_mul (hC₂ y) h1 (norm_nonneg _) hC₂0
        _ = C₂ * (L * ‖v‖) * ‖A‖ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      positivity
  have hT₂0 : ∀ y ∉ K, T₂ y = 0 := fun y hy => by
    simp [T₂, image_eq_zero_of_notMem_tsupport hy]
  have hT₂m : AEStronglyMeasurable T₂ volume := by
    refine (hψ.continuous.aestronglyMeasurable).smul ?_
    exact (ContinuousLinearMap.apply ℝ (Tgt m)).continuous.comp_aestronglyMeasurable
      (measurable_fderiv_apply_const ℝ Φ v).aestronglyMeasurable
  have hlimR := tendsto_integral_clm_comp hKc hΦK hL0 hT₂m hT₂b hT₂0 hq
    (fun n => (hvnc n).aestronglyMeasurable)
    (eventually_memLp_of_tendsto (fun n => (hvnc n).aestronglyMeasurable) hgI hconvg)
    hgI hconvg
  -- identification of the limits
  have hL' : ∫ y, T₁ y (V.indicator f.toFun (Φ y)) = ∫ y, fderiv ℝ ψ y v • g₀ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · show fderiv ℝ ψ y v • V.indicator f.toFun (Φ y) = fderiv ℝ ψ y v • f.toFun (Φ y)
      rw [indicator_of_mem (hΦKV (mem_image_of_mem Φ hy))]
    · simp [T₁, fderiv_eq_zero_of_notMem_tsupport hy]
  have hR' : ∫ y, T₂ y (V.indicator f.grad (Φ y)) = ∫ y, ψ y • G y v := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · show ψ y • V.indicator f.grad (Φ y) (fderiv ℝ Φ y v) = ψ y • ((f.grad (Φ y)).comp (fderiv ℝ Φ y)) v
      rw [indicator_of_mem (hΦKV (mem_image_of_mem Φ hy))]; rfl
    · simp [T₂, image_eq_zero_of_notMem_tsupport hy]
  have hLn : ∀ n, ∫ y, T₁ y (fn n (Φ y)) = ∫ y, fderiv ℝ ψ y v • fn n (Φ y) := fun n => rfl
  have hRn : ∀ n, ∫ y, T₂ y (vn n (Φ y)) = ∫ y, ψ y • vn n (Φ y) (fderiv ℝ Φ y v) := fun n => rfl
  rw [← hL', ← hR']
  refine tendsto_nhds_unique hlimL ?_
  have := hlimR.neg
  refine this.congr fun n => ?_
  rw [hLn, hid n, hRn]

end StochHomog
