import StochHomog.Prop31
import Homogenization.Morrey

/-!
# Proof of the cited `Lᵖ`-differentiability ([Ziemer, Theorem 3.4.2]): `CitedLpDifferentiability`

For `u ∈ W^{1,p}(O;ℝᵐ)`, `1 ≤ p < ∞`, `O` open, for a.e. `x₀ ∈ O` there is `a` with
`ρ^{-p} ⨍_{Q_ρ(x₀)} |u - a - ∇u(x₀)(· - x₀)|ᵖ → 0` (`citedLpDifferentiability`).

* **Poincaré–Wirtinger inequality on cubes, double-integral form** (`pw2_C1`, `pw2_weak`):
  `∫_Q ∫_Q |v(w) - v(y)|ᵖ ≤ 2ᴺ rᵖ |Q| ∫_Q |∇v|ᵖ` for `Q` a cube of side `r`; for `C¹` functions
  by the fundamental theorem of calculus on segments, Jensen on `[0,1]` and the homotheties of
  ratio `t` (center `y`, if `t ≥ 1/2`) or `1 - t` (center `w`, if `t < 1/2`); for weakly
  differentiable functions by mollification and Fatou's lemma.
* At a.e. `x₀` (an `Lᵖ` Lebesgue point of `u` and of `∇u`), choosing on each cube a value
  `c(s) = v(y_s)` with `⨍_{Q_s} |v - c(s)|ᵖ ≤ 2ᴺ sᵖ ⨍_{Q_s} |∇u - ∇u(x₀)|ᵖ`, a dyadic telescoping
  gives `|c(ρ) - u(x₀)| = o(ρ)`, hence the result with `a = u(x₀)`.

The Morrey file of the library (`Homogenization.Morrey`) provides the segment estimate, the
homothety change of variables, the mollification framework and the Lebesgue points.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Convolution

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- **Jensen** on a probability space, for `q ≥ 1`: `(∫ g)^q ≤ ∫ g^q`. -/
theorem lintegral_rpow_le_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, g a ∂μ) ^ q ≤ ∫⁻ a, g a ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  have hc := Real.HolderConjugate.conjExponent hq1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hg aemeasurable_const (g := fun _ => 1)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  have hq0 : 0 < q := by linarith
  calc (∫⁻ a, g a ∂μ) ^ q ≤ ((∫⁻ a, g a ^ q ∂μ) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow h hq0.le
    _ = ∫⁻ a, g a ^ q ∂μ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

instance : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- The homothety of center `y ∈ Q` and ratio `t ∈ ]0,1]`:
`∫_Q G(y + t(w - y)) dw ≤ t^{-N} ∫_Q G`. -/
theorem setLIntegral_comp_homothety_cube_le (G : Sp N → ℝ≥0∞) {r t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) {c y : Sp N} (hy : y ∈ cube r c) :
    ∫⁻ w in cube r c, G (homothety y t w) ≤ ENNReal.ofReal ((t ^ N)⁻¹) * ∫⁻ z in cube r c, G z := by
  set Qt := cube (t * r) (homothety y t c)
  calc ∫⁻ w in cube r c, G (homothety y t w)
      ≤ ∫⁻ w in homothety y t ⁻¹' Qt, G (homothety y t w) :=
        lintegral_mono_set fun w hw => homothety_mem_cube ht hw
    _ = ENNReal.ofReal |(t ^ N)⁻¹| * ∫⁻ z in Qt, G z :=
        setLIntegral_comp_homothety G ht y (isOpen_cube _ _).measurableSet
    _ ≤ ENNReal.ofReal ((t ^ N)⁻¹) * ∫⁻ z in cube r c, G z := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
        exact cube_homothety_subset ht1 hy

/-- `t^{-N} ≤ 2ᴺ` for `t ≥ 1/2`. -/
theorem ofReal_inv_pow_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    ENNReal.ofReal ((t ^ N)⁻¹) ≤ 2 ^ N := by
  have ht0 : 0 < t := by linarith
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_pow]
  gcongr
  rw [inv_le_comm₀ ht0 (by norm_num)]
  linarith

/-- **Poincaré–Wirtinger on a cube, double-integral form, for `C¹` functions**:
`∫_Q ∫_Q |f(w) - f(y)|^q ≤ 2ᴺ r^q |Q| ∫_Q |∇f|^q`. -/
theorem pw2_C1 [NeZero N] {q : ℝ} (hq : 1 ≤ q) {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) {r : ℝ}
    (hr : 0 < r) (c : Sp N) :
    ∫⁻ y in cube r c, ∫⁻ w in cube r c, ‖f w - f y‖ₑ ^ q ≤
      ENNReal.ofReal (r ^ q) * 2 ^ N * volume (cube r c) *
        ∫⁻ z in cube r c, ‖fderiv ℝ f z‖ₑ ^ q := by
  set Q := cube r c
  have hQm : MeasurableSet Q := (isOpen_cube r c).measurableSet
  have hq0 : 0 < q := by linarith
  set G : Sp N → ℝ≥0∞ := fun z => ‖fderiv ℝ f z‖ₑ ^ q
  have hcont := hf.continuous_fderiv one_ne_zero
  have hGm : Measurable G := hcont.measurable.enorm.pow_const q
  have hH : Continuous (fun x : (Sp N × Sp N) × ℝ => homothety x.1.1 x.2 x.1.2) := by
    unfold homothety; fun_prop
  set F : Sp N → Sp N → ℝ → ℝ≥0∞ := fun y w t => G (homothety y t w)
  have hFm : Measurable (fun x : (Sp N × Sp N) × ℝ => F x.1.1 x.1.2 x.2) := hGm.comp hH.measurable
  -- pointwise estimate
  have hpt : ∀ y ∈ Q, ∀ w ∈ Q, ‖f w - f y‖ₑ ^ q ≤
      ENNReal.ofReal (r ^ q) * ∫⁻ t in Ioc (0 : ℝ) 1, F y w t := by
    intro y hy w hw
    have hhc : Continuous fun t : ℝ => homothety y t w := by unfold homothety; fun_prop
    have hgm : AEMeasurable (fun t => ‖fderiv ℝ f (homothety y t w)‖ₑ)
        (volume.restrict (Ioc (0 : ℝ) 1)) := (hcont.comp hhc).measurable.enorm.aemeasurable
    have h1 : ‖f w - f y‖ₑ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ) *
        ENNReal.ofReal r := by
      calc ‖f w - f y‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ * ‖w - y‖ₑ :=
            enorm_sub_le_lintegral_fderiv hf y w
        _ = (∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ) * ‖w - y‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ _ := by
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (norm_sub_le_of_mem_cube hy hw)
    calc ‖f w - f y‖ₑ ^ q
        ≤ ((∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ) * ENNReal.ofReal r) ^ q :=
          ENNReal.rpow_le_rpow h1 hq0.le
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ) ^ q * ENNReal.ofReal (r ^ q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg hr.le hq0.le]
      _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, F y w t) * ENNReal.ofReal (r ^ q) := by
          gcongr
          exact lintegral_rpow_le_of_prob hgm hq
      _ = _ := mul_comm _ _
  -- the bound for each `t`
  have hswapHom : ∀ (y w : Sp N) (t : ℝ), homothety y t w = homothety w (1 - t) y := fun y w t => by
    unfold homothety; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hFm2 : ∀ t, Measurable (uncurry fun y w => F y w t) := fun t => by
    have h : Measurable fun x : Sp N × Sp N => G (homothety x.1 t x.2) :=
      hGm.comp (hH.comp (continuous_id.prodMk continuous_const)).measurable
    exact h
  have hJ : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ w in Q, F y w t ≤ 2 ^ N * volume Q * ∫⁻ z in Q, G z := by
    intro t ht
    by_cases ht2 : 1 / 2 ≤ t
    · calc ∫⁻ y in Q, ∫⁻ w in Q, F y w t ≤ ∫⁻ _ in Q, 2 ^ N * ∫⁻ z in Q, G z := by
            refine setLIntegral_mono' hQm fun y hy => ?_
            refine (setLIntegral_comp_homothety_cube_le G ht.1 ht.2 hy).trans ?_
            gcongr
            exact ofReal_inv_pow_le ht2
        _ = _ := by rw [setLIntegral_const]; ring
    · push Not at ht2
      rw [lintegral_lintegral_swap (hFm2 t).aemeasurable]
      calc ∫⁻ w in Q, ∫⁻ y in Q, F y w t ≤ ∫⁻ _ in Q, 2 ^ N * ∫⁻ z in Q, G z := by
            refine setLIntegral_mono' hQm fun w hw => ?_
            have hfun : (fun y => F y w t) = fun y => G (homothety w (1 - t) y) :=
              funext fun y => by simp only [F]; rw [hswapHom]
            rw [hfun]
            refine (setLIntegral_comp_homothety_cube_le G (by linarith) (by linarith [ht.1])
              hw).trans ?_
            gcongr
            exact ofReal_inv_pow_le (by linarith)
        _ = _ := by rw [setLIntegral_const]; ring
  -- integration
  have hFyt : ∀ y, Measurable (uncurry fun w t => F y w t) := fun y => by
    have h : Measurable fun x : Sp N × ℝ => G (homothety y x.2 x.1) :=
      hGm.comp (hH.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
    exact h
  have hH : Measurable (uncurry fun y t => ∫⁻ w in Q, F y w t) := by
    have : Measurable fun x : (Sp N × ℝ) × Sp N => G (homothety x.1.1 x.1.2 x.2) :=
      hGm.comp (hH.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk
        continuous_fst.snd)).measurable
    exact this.lintegral_prod_right'
  calc ∫⁻ y in Q, ∫⁻ w in Q, ‖f w - f y‖ₑ ^ q
      ≤ ∫⁻ y in Q, ∫⁻ w in Q, ENNReal.ofReal (r ^ q) * ∫⁻ t in Ioc (0 : ℝ) 1, F y w t :=
        setLIntegral_mono' hQm fun y hy => setLIntegral_mono' hQm fun w hw => hpt y hy w hw
    _ = ENNReal.ofReal (r ^ q) * ∫⁻ y in Q, ∫⁻ w in Q, ∫⁻ t in Ioc (0 : ℝ) 1, F y w t := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (r ^ q) * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Q, ∫⁻ w in Q, F y w t := by
        congr 1
        simp_rw [lintegral_lintegral_swap (hFyt _).aemeasurable]
        exact lintegral_lintegral_swap hH.aemeasurable
    _ ≤ ENNReal.ofReal (r ^ q) * ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ N * volume Q * ∫⁻ z in Q, G z := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc hJ)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp only [sub_zero, ENNReal.ofReal_one, mul_one]
        ring

/-- `∫ |f|^q = ‖f‖_{L^q}^q`. -/
theorem lintegral_enorm_rpow_eq_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : α → E) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Fatou's lemma for the double integral `∫_S ∫_S |f(w) - f(y)|^q`. -/
theorem double_fatou {f : ℕ → Sp N → Tgt m} {F : Sp N → Tgt m} (hf : ∀ n, Continuous (f n))
    (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) (S : Set (Sp N)) (q : ℝ) :
    ∫⁻ y in S, ∫⁻ w in S, ‖F w - F y‖ₑ ^ q ≤
      liminf (fun n => ∫⁻ y in S, ∫⁻ w in S, ‖f n w - f n y‖ₑ ^ q) atTop := by
  have hmeas : ∀ n, Measurable fun x : Sp N × Sp N => ‖f n x.2 - f n x.1‖ₑ ^ q := fun n =>
    (((hf n).comp continuous_snd).sub ((hf n).comp continuous_fst)).measurable.enorm.pow_const q
  have hin : ∀ n y, AEMeasurable (fun w => ‖f n w - f n y‖ₑ ^ q) (volume.restrict S) :=
    fun n y => ((hmeas n).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hout : ∀ n, AEMeasurable (fun y => ∫⁻ w in S, ‖f n w - f n y‖ₑ ^ q)
      (volume.restrict S) := fun n =>
    (hmeas n).lintegral_prod_right'.aemeasurable
  calc ∫⁻ y in S, ∫⁻ w in S, ‖F w - F y‖ₑ ^ q
      ≤ ∫⁻ y in S, liminf (fun n => ∫⁻ w in S, ‖f n w - f n y‖ₑ ^ q) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hlim] with y hy
        calc ∫⁻ w in S, ‖F w - F y‖ₑ ^ q
            = ∫⁻ w in S, liminf (fun n => ‖f n w - f n y‖ₑ ^ q) atTop := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae hlim] with w hw
              have h : Tendsto (fun n => ‖f n w - f n y‖ₑ ^ q) atTop (𝓝 (‖F w - F y‖ₑ ^ q)) :=
                ((ENNReal.continuous_rpow_const).tendsto _).comp ((hw.sub hy).enorm)
              exact h.liminf_eq.symm
          _ ≤ _ := lintegral_liminf_le' fun n => hin n y
    _ ≤ _ := lintegral_liminf_le' hout

/-- **Poincaré–Wirtinger on a cube, double-integral form, for weakly differentiable functions**
(with an affine correction `ξ`), by mollification and Fatou's lemma. -/
theorem pw2_weak [NeZero N] {q : ℝ} (hq : 1 ≤ q) {U : Set (Sp N)} {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hφ : MemLp φ (ENNReal.ofReal q) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) (hweak : HasWeakGrad U φ g) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) {c : Sp N} (hU : ∀ z ∈ cube r c, closedBall z δ ⊆ U) (ξ : Mat m N) :
    ∫⁻ y in cube r c, ∫⁻ w in cube r c, ‖(φ w - ξ w) - (φ y - ξ y)‖ₑ ^ q ≤
      ENNReal.ofReal (r ^ q) * 2 ^ N * volume (cube r c) *
        ∫⁻ z in cube r c, ‖g z - ξ‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hφl : LocallyIntegrable φ volume := hφ.locallyIntegrable hp1
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable hp1
  have hQm : MeasurableSet (cube r c) := (isOpen_cube r c).measurableSet
  set K : ℝ≥0∞ := ENNReal.ofReal (r ^ q) * 2 ^ N * volume (cube r c)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) (volume_cube_ne_top r c)
  set B : ℝ≥0∞ := eLpNorm (fun w => g w - ξ) (ENNReal.ofReal q) (volume.restrict (cube r c))
  set η : ℕ → ContDiffBump (0 : Sp N) := fun n =>
    halfBump (show 0 < δ / ((n : ℝ) + 2) by positivity)
  have hrOut : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hKb : ∀ᶠ n in atTop, (η n).rOut ≤ 2 * (η n).rIn :=
    Eventually.of_forall fun n => by
      simp only [η, halfBump]; linarith [show 0 < δ / ((n : ℝ) + 2) by positivity]
  have hrδ : ∀ n, (η n).rOut ≤ δ := fun n => by
    change δ / ((n : ℝ) + 2) ≤ δ
    rw [div_le_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hφae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrOut hKb hφl
  set u : ℕ → Sp N → Tgt m := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  set v : ℕ → Sp N → Mat m N := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  set A : Sp N → Tgt m := fun w => ξ w
  have hAd : ∀ w, HasFDerivAt A ξ w := fun w => ξ.hasFDerivAt
  have hA : ContDiff ℝ 1 A := ξ.contDiff
  have hu : ∀ n, ContDiff ℝ 1 (u n) := fun n =>
    (η n).hasCompactSupport_normed.contDiff_convolution_left _ (η n).contDiff_normed hφl
  have hder : ∀ n, ∀ w ∈ cube r c, fderiv ℝ (u n - A) w = v n w - ξ := by
    intro n w hw
    rw [fderiv_sub ((hu n).differentiable one_ne_zero w) (hAd w).differentiableAt,
      (hAd w).fderiv]
    congr 1
    exact fderiv_convolution_eq_convolution_grad_local (φg := (φ, g)) hφl hgl hweak (η n)
      ((closedBall_subset_closedBall (hrδ n)).trans (hU w hw))
  -- the inequality for the mollified functions
  have hpw : ∀ n, ∫⁻ y in cube r c, ∫⁻ w in cube r c, ‖(u n - A) w - (u n - A) y‖ₑ ^ q ≤
      K * ∫⁻ z in cube r c, ‖v n z - ξ‖ₑ ^ q := by
    intro n
    refine (pw2_C1 hq ((hu n).sub hA) hr c).trans (le_of_eq ?_)
    congr 1
    exact setLIntegral_congr_fun hQm fun z hz => by
      rw [show (fun x => u n x - A x) = u n - A from rfl, hder n z hz]
  have hvc : ∀ n, Continuous (v n) := fun n =>
    (η n).hasCompactSupport_normed.continuous_convolution_left _ (η n).continuous_normed hgl
  have hbound : ∀ n, eLpNorm (fun w => v n w - ξ) (ENNReal.ofReal q) (volume.restrict (cube r c))
      ≤ eLpNorm (v n - g) (ENNReal.ofReal q) volume + B := by
    intro n
    have he : (fun w => v n w - ξ) = (v n - g) + fun w => g w - ξ := by
      funext w; simp
    rw [he]
    refine (eLpNorm_add_le ((hvc n).aestronglyMeasurable.sub hg.1).restrict
      (hg.1.sub aestronglyMeasurable_const).restrict hp1).trans ?_
    gcongr
    · exact Measure.restrict_le_self
    · exact le_rfl
  have hconv : Tendsto (fun n => eLpNorm (v n - g) (ENNReal.ofReal q) volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_bump_convolution_sub hq hg hrOut
  have hrhs : Tendsto (fun n => K * (eLpNorm (v n - g) (ENNReal.ofReal q) volume + B) ^ q)
      atTop (𝓝 (K * B ^ q)) := by
    have hc : Continuous fun x : ℝ≥0∞ => (x + B) ^ q :=
      (ENNReal.continuous_rpow_const).comp (continuous_id.add continuous_const)
    have := ENNReal.Tendsto.const_mul ((hc.tendsto 0).comp hconv) (Or.inr hK)
    simpa using this
  -- Fatou
  have hlimA : ∀ᵐ x, Tendsto (fun n => (u n - A) x) atTop (𝓝 (φ x - ξ x)) :=
    hφae.mono fun x hx => hx.sub_const _
  calc ∫⁻ y in cube r c, ∫⁻ w in cube r c, ‖(φ w - ξ w) - (φ y - ξ y)‖ₑ ^ q
      ≤ liminf (fun n => ∫⁻ y in cube r c, ∫⁻ w in cube r c,
          ‖(u n - A) w - (u n - A) y‖ₑ ^ q) atTop :=
        double_fatou (fun n => ((hu n).sub hA).continuous) hlimA (cube r c) q
    _ ≤ liminf (fun n => K * (eLpNorm (v n - g) (ENNReal.ofReal q) volume + B) ^ q) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => (hpw n).trans ?_)
        rw [lintegral_enorm_rpow_eq_eLpNorm (fun z => v n z - ξ) hq0]
        gcongr
        exact hbound n
    _ = K * B ^ q := hrhs.liminf_eq
    _ = K * ∫⁻ z in cube r c, ‖g z - ξ‖ₑ ^ q := by
        rw [lintegral_enorm_rpow_eq_eLpNorm (fun z => g z - ξ) hq0]

/-! ### Averages on cubes -/

/-- The normalized Lebesgue measure on `Q_s(x₀)`. -/
noncomputable def avgM (s : ℝ) (x₀ : Sp N) : Measure (Sp N) :=
  (volume (cube s x₀))⁻¹ • volume.restrict (cube s x₀)

theorem avgM_univ {s : ℝ} (hs : 0 < s) (x₀ : Sp N) : avgM s x₀ univ = 1 := by
  rw [avgM, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (volume_cube_ne_zero' hs x₀) (volume_cube_ne_top s x₀)]

/-- `‖f‖^q_{Lq(avgM)} = ⨍_{Q_s} |f|^q`. -/
theorem eLpNorm_avgM_rpow {E : Type*} [NormedAddCommGroup E] (f : Sp N → E) {q : ℝ} (hq : 0 < q)
    (s : ℝ) (x₀ : Sp N) :
    eLpNorm f (ENNReal.ofReal q) (avgM s x₀) ^ q =
      (volume (cube s x₀))⁻¹ * ∫⁻ y in cube s x₀, ‖f y‖ₑ ^ q := by
  rw [← lintegral_enorm_rpow_eq_eLpNorm f hq, avgM, lintegral_smul_measure, smul_eq_mul]

theorem eLpNorm_avgM_le_of_rpow {E : Type*} [NormedAddCommGroup E] {f : Sp N → E} {q : ℝ}
    (hq : 0 < q) {s : ℝ} {x₀ : Sp N} {B : ℝ≥0∞}
    (h : (volume (cube s x₀))⁻¹ * ∫⁻ y in cube s x₀, ‖f y‖ₑ ^ q ≤ B ^ q) :
    eLpNorm f (ENNReal.ofReal q) (avgM s x₀) ≤ B := by
  rw [← eLpNorm_avgM_rpow f hq] at h
  exact (ENNReal.rpow_le_rpow_iff hq).1 h

/-- The `Lq(avgM)` norm of a constant. -/
theorem eLpNorm_avgM_const {E : Type*} [NormedAddCommGroup E] (c : E) {q : ℝ} (hq : 0 < q)
    {s : ℝ} (hs : 0 < s) (x₀ : Sp N) :
    eLpNorm (fun _ : Sp N => c) (ENNReal.ofReal q) (avgM s x₀) = ‖c‖ₑ := by
  rw [eLpNorm_const' c (by simpa using hq) ENNReal.ofReal_ne_top, avgM_univ hs, ENNReal.one_rpow,
    mul_one]

/-- Halving the cube: `‖f‖_{Lq(avgM (s/2))} ≤ 2^{N/q} ‖f‖_{Lq(avgM s)}`. -/
theorem eLpNorm_avgM_half_le {E : Type*} [NormedAddCommGroup E] (f : Sp N → E) {q : ℝ}
    (hq : 0 < q) {s : ℝ} (hs : 0 < s) (x₀ : Sp N) :
    eLpNorm f (ENNReal.ofReal q) (avgM (s / 2) x₀) ≤
      (2 ^ N : ℝ≥0∞) ^ (1 / q) * eLpNorm f (ENNReal.ofReal q) (avgM s x₀) := by
  have hle : avgM (s / 2) x₀ ≤ (2 ^ N : ℝ≥0∞) • avgM s x₀ := by
    have hvol : volume (cube (s / 2) x₀) = (2 ^ N : ℝ≥0∞)⁻¹ * volume (cube s x₀) := by
      rw [volume_cube, volume_cube, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
        div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]
    have hinv : (volume (cube (s / 2) x₀))⁻¹ = (2 ^ N : ℝ≥0∞) * (volume (cube s x₀))⁻¹ := by
      rw [hvol, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv]
    rw [avgM, avgM, hinv, smul_smul]
    have hr : volume.restrict (cube (s / 2) x₀) ≤ volume.restrict (cube s x₀) :=
      Measure.restrict_mono (cube_subset_cube_of_le (by linarith) x₀) le_rfl
    refine Measure.le_iff'.2 fun S => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (hr S)
  refine (eLpNorm_mono_measure f hle).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le, smul_eq_mul]

/-- On each cube, a value `c` with `‖v - c‖_{Lq(avgM s)} ≤ s 2^{N/q} ‖∇φ - ξ‖_{Lq(avgM s)}`,
`v = φ - ξ`. -/
theorem exists_center_pw [NeZero N] {q : ℝ} (hq : 1 ≤ q) {U : Set (Sp N)} {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hφm : Measurable φ) (hφ : MemLp φ (ENNReal.ofReal q) volume)
    (hg : MemLp g (ENNReal.ofReal q) volume) (hweak : HasWeakGrad U φ g) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) {x₀ : Sp N} (hU : ∀ z ∈ cube s x₀, closedBall z δ ⊆ U) (ξ : Mat m N) :
    ∃ c : Tgt m, eLpNorm (fun w => (φ w - ξ w) - c) (ENNReal.ofReal q) (avgM s x₀) ≤
      ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / q) *
        eLpNorm (fun w => g w - ξ) (ENNReal.ofReal q) (avgM s x₀) := by
  have hq0 : 0 < q := by linarith
  set Q := cube s x₀
  set V := volume Q
  have hV0 : V ≠ 0 := volume_cube_ne_zero' hs x₀
  have hVt : V ≠ ⊤ := volume_cube_ne_top s x₀
  set G := ∫⁻ z in Q, ‖g z - ξ‖ₑ ^ q
  set F : Sp N → ℝ≥0∞ := fun y => ∫⁻ w in Q, ‖(φ w - ξ w) - (φ y - ξ y)‖ₑ ^ q
  have hpw : ∫⁻ y in Q, F y ≤ ENNReal.ofReal (s ^ q) * 2 ^ N * V * G := pw2_weak hq hφ hg hweak hs hδ hU ξ
  have hFm : Measurable F := by
    have : Measurable fun x : Sp N × Sp N => ‖(φ x.2 - ξ x.2) - (φ x.1 - ξ x.1)‖ₑ ^ q :=
      (((hφm.comp measurable_snd).sub (ξ.continuous.measurable.comp measurable_snd)).sub
        ((hφm.comp measurable_fst).sub (ξ.continuous.measurable.comp measurable_fst))).enorm.pow_const q
    exact this.lintegral_prod_right'
  have hμ : volume.restrict Q ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hV0
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hVt
  obtain ⟨y, -, hy⟩ := exists_notMem_null_le_laverage hμ hFm.aemeasurable
    (N := Qᶜ) (by
      rw [Measure.restrict_apply (isOpen_cube s x₀).measurableSet.compl, compl_inter_self,
        measure_empty])
  rw [laverage_eq, Measure.restrict_apply_univ] at hy
  refine ⟨φ y - ξ y, eLpNorm_avgM_le_of_rpow hq0 ?_⟩
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hs.le hq0.le, eLpNorm_avgM_rpow _ hq0]
  calc V⁻¹ * F y ≤ V⁻¹ * ((ENNReal.ofReal (s ^ q) * 2 ^ N * V * G) / V) := by
        gcongr
        exact hy.trans (ENNReal.div_le_div_right hpw _)
    _ = ENNReal.ofReal (s ^ q) * 2 ^ N * (V⁻¹ * G) := by
        rw [ENNReal.mul_div_right_comm, ENNReal.mul_div_cancel_right hV0 hVt]
        ring

/-- Dyadic telescoping: if `|c(ρ/2ᵏ) - c(ρ/2ᵏ⁺¹)| ≤ C (ρ/2ᵏ) S` and `c(ρ/2ᵏ) → a`, then
`|c(ρ) - a| ≤ 2 C ρ S`. -/
theorem enorm_sub_le_of_dyadic {E : Type*} [NormedAddCommGroup E] (c : ℝ → E) {a : E} {ρ : ℝ}
    (hρ : 0 < ρ) {C S : ℝ≥0∞}
    (hstep : ∀ k : ℕ, ‖c (ρ / 2 ^ k) - c (ρ / 2 ^ (k + 1))‖ₑ ≤ C * ENNReal.ofReal (ρ / 2 ^ k) * S)
    (hlim : Tendsto (fun k : ℕ => c (ρ / 2 ^ k)) atTop (𝓝 a)) :
    ‖c ρ - a‖ₑ ≤ 2 * C * ENNReal.ofReal ρ * S := by
  set f : ℕ → E := fun k => c (ρ / 2 ^ k)
  have hgeom : ∀ k : ℕ, ENNReal.ofReal (ρ / 2 ^ k) = ENNReal.ofReal ρ * 2⁻¹ ^ k := fun k => by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have htsum : ∑' k : ℕ, C * ENNReal.ofReal (ρ / 2 ^ k) * S = 2 * C * ENNReal.ofReal ρ * S := by
    simp_rw [hgeom]
    rw [show (fun k : ℕ => C * (ENNReal.ofReal ρ * 2⁻¹ ^ k) * S) =
        fun k => (C * ENNReal.ofReal ρ * S) * 2⁻¹ ^ k from funext fun k => by ring,
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    ring
  have hn : ∀ n, edist (f 0) (f n) ≤ 2 * C * ENNReal.ofReal ρ * S := fun n => by
    refine (edist_le_Ico_sum_edist f (Nat.zero_le n)).trans ?_
    rw [← htsum]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _)
    rw [edist_eq_enorm_sub]
    exact hstep k
  have hf0 : f 0 = c ρ := by simp [f]
  have hlim' : Tendsto (fun n => edist (f 0) (f n)) atTop (𝓝 (edist (f 0) a)) :=
    (continuous_const.edist continuous_id).tendsto a |>.comp hlim
  rw [← hf0, ← edist_eq_enorm_sub]
  exact le_of_tendsto' hlim' hn

theorem HasWeakGrad.congr_ae_left {U : Set (Sp N)} {f f' : Sp N → Tgt m} {g : Sp N → Mat m N}
    (h : HasWeakGrad U f g) (hff : f =ᵐ[volume] f') : HasWeakGrad U f' g := by
  intro ψ h1 h2 h3 v
  rw [← h ψ h1 h2 h3 v]
  exact integral_congr_ae (hff.mono fun x hx => by simp only [hx]) |>.symm

/-- `sup_{t ∈ ]0,ρ]} ε(t) → 0` when `ε(t) → 0`. -/
theorem tendsto_iSup_Ioc_of_tendsto {ε : ℝ → ℝ≥0∞} (h : Tendsto ε (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ => ⨆ t ∈ Ioc (0 : ℝ) ρ, ε t) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro η hη
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h η hη)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  exact iSup₂_le fun t ht => hsub ⟨ht.1, lt_of_le_of_lt ht.2 hρ.2⟩

/-- `Lq(avgM s)` norms of functions with `⨍|f|^q → 0` tend to `0`. -/
theorem tendsto_eLpNorm_avgM_of_tendsto {E : Type*} [NormedAddCommGroup E] {f : Sp N → E}
    {q : ℝ} (hq : 0 < q) {x₀ : Sp N}
    (h : Tendsto (fun ρ => (∫⁻ z in cube ρ x₀, ‖f z‖ₑ ^ q) / volume (cube ρ x₀)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ => eLpNorm f (ENNReal.ofReal q) (avgM ρ x₀)) (𝓝[>] 0) (𝓝 0) := by
  have h' : Tendsto (fun ρ => eLpNorm f (ENNReal.ofReal q) (avgM ρ x₀) ^ q) (𝓝[>] 0) (𝓝 0) := by
    refine h.congr fun ρ => ?_
    rw [eLpNorm_avgM_rpow f hq, ENNReal.div_eq_inv_mul]
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp h'
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hc
  refine hc.congr fun ρ => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **`Lᵖ`-differentiability at a point** where `φ` and `∇φ` have `Lᵖ` Lebesgue points. -/
theorem lpDiff_at [NeZero N] {q : ℝ} (hq : 1 ≤ q) {U : Set (Sp N)} (hUo : IsOpen U)
    {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (hφm : Measurable φ)
    (hφ : MemLp φ (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hweak : HasWeakGrad U φ g) {x₀ : Sp N} (hx₀ : x₀ ∈ U)
    (hG : Tendsto (fun ρ => (∫⁻ z in cube ρ x₀, ‖g z - g x₀‖ₑ ^ q) / volume (cube ρ x₀))
      (𝓝[>] 0) (𝓝 0))
    (hF : Tendsto (fun ρ => (∫⁻ z in cube ρ x₀, ‖φ z - φ x₀‖ₑ ^ q) / volume (cube ρ x₀))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ => ENNReal.ofReal ρ⁻¹ ^ q *
        eLpNorm (fun w => φ w - affineMap (φ x₀) (g x₀) x₀ w) (ENNReal.ofReal q) (avgM ρ x₀) ^ q)
      (𝓝[>] 0) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  set ξ := g x₀
  set v : Sp N → Tgt m := fun w => φ w - ξ w
  set a' : Tgt m := v x₀
  have hvm : Measurable v := hφm.sub ξ.continuous.measurable
  set K : ℝ≥0∞ := (2 ^ N : ℝ≥0∞) ^ (1 / q)
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  -- `ε(s) = ‖∇φ - ξ‖_{Lq(avgM s)} → 0`
  set ε : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun w => g w - ξ) (ENNReal.ofReal q) (avgM s x₀)
  have hε : Tendsto ε (𝓝[>] 0) (𝓝 0) := tendsto_eLpNorm_avgM_of_tendsto hq0 hG
  set S : ℝ → ℝ≥0∞ := fun ρ => ⨆ t ∈ Ioc (0 : ℝ) ρ, ε t
  have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := tendsto_iSup_Ioc_of_tendsto hε
  have hεS : ∀ ρ t, 0 < t → t ≤ ρ → ε t ≤ S ρ := fun ρ t ht htρ =>
    le_iSup₂ (f := fun t (_ : t ∈ Ioc (0 : ℝ) ρ) => ε t) t ⟨ht, htρ⟩
  -- `d(s) = ‖v - v(x₀)‖_{Lq(avgM s)} → 0`
  have hd : Tendsto (fun s => eLpNorm (fun w => v w - a') (ENNReal.ofReal q) (avgM s x₀))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_eLpNorm_avgM_of_tendsto hq0 hF
    have h2 : Tendsto (fun s : ℝ => ENNReal.ofReal (‖ξ‖ * s)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun s : ℝ => ENNReal.ofReal (‖ξ‖ * s) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have he : (fun w => v w - a') = (fun w => φ w - φ x₀) - fun w => ξ (w - x₀) := by
      funext w; simp only [v, a', Pi.sub_apply, map_sub]; abel
    rw [he]
    refine (eLpNorm_sub_le (hφm.sub_const _).aestronglyMeasurable
      (ξ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable hp1).trans ?_
    gcongr
    refine (eLpNorm_le_of_ae_bound (C := ‖ξ‖ * s) ?_).trans (le_of_eq ?_)
    · have hac : avgM s x₀ ≪ volume.restrict (cube s x₀) := Measure.smul_absolutelyContinuous
      filter_upwards [hac.ae_le (ae_restrict_mem (isOpen_cube s x₀).measurableSet)] with w hw
      refine (ξ.le_opNorm _).trans ?_
      gcongr
      exact norm_sub_le_of_mem_cube (self_mem_cube hs x₀) hw
    · rw [avgM_univ hs, ENNReal.one_rpow, one_mul]
  -- the centers `c(s)` for `s < R/2`
  have hU : ∀ s, 0 < s → s < R / 2 → ∀ z ∈ cube s x₀, closedBall z (R / 4) ⊆ U := by
    intro s hs hsR z hz w hw
    apply hball
    rw [cube_eq_ball hs x₀] at hz
    have h1 := mem_ball.1 hz
    have h2 := mem_closedBall.1 hw
    rw [mem_ball]
    linarith [dist_triangle w z x₀]
  have hc : ∀ s : ℝ, ∃ c : Tgt m, 0 < s → s < R / 2 →
      eLpNorm (fun w => v w - c) (ENNReal.ofReal q) (avgM s x₀) ≤ ENNReal.ofReal s * K * ε s := by
    intro s
    by_cases h : 0 < s ∧ s < R / 2
    · obtain ⟨c, hc⟩ := exists_center_pw hq hφm hφ hg hweak h.1 (by linarith) (hU s h.1 h.2) ξ
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hc
  -- the final bound for `ρ < R/2`
  set C' : ℝ≥0∞ := K + 2 * (K + K * K)
  have hC' : C' ≠ ⊤ := by
    simp only [C']
    exact ENNReal.add_ne_top.2 ⟨hK, ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨hK, ENNReal.mul_ne_top hK hK⟩)⟩
  have hmain : ∀ ρ, 0 < ρ → ρ < R / 2 →
      eLpNorm (fun w => v w - a') (ENNReal.ofReal q) (avgM ρ x₀) ≤ C' * ENNReal.ofReal ρ * S ρ := by
    intro ρ hρ hρR
    have hsk : ∀ k : ℕ, 0 < ρ / 2 ^ k ∧ ρ / 2 ^ k < R / 2 ∧ ρ / 2 ^ k ≤ ρ := fun k => by
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      refine ⟨by positivity, lt_of_le_of_lt ?_ hρR, ?_⟩ <;>
        exact div_le_self hρ.le h1
    -- the steps
    have hstep : ∀ k : ℕ, ‖c (ρ / 2 ^ k) - c (ρ / 2 ^ (k + 1))‖ₑ ≤
        (K + K * K) * ENNReal.ofReal (ρ / 2 ^ k) * S ρ := by
      intro k
      set s := ρ / 2 ^ k
      obtain ⟨hs0, hsR, hsρ⟩ := hsk k
      obtain ⟨hs0', hsR', hsρ'⟩ := hsk (k + 1)
      have hs' : ρ / 2 ^ (k + 1) = s / 2 := by simp only [s]; rw [pow_succ]; ring
      have hconst : ‖c s - c (s / 2)‖ₑ = eLpNorm (fun _ : Sp N => c s - c (s / 2))
          (ENNReal.ofReal q) (avgM (s / 2) x₀) := (eLpNorm_avgM_const _ hq0 (by linarith) x₀).symm
      have he : (fun _ : Sp N => c s - c (s / 2)) =
          (fun w => v w - c (s / 2)) - fun w => v w - c s := by funext w; simp
      rw [hs', hconst, he]
      have hle1 := hc (s / 2) (by linarith) (by linarith)
      have hle2 := hc s hs0 hsR
      calc eLpNorm ((fun w => v w - c (s / 2)) - fun w => v w - c s) (ENNReal.ofReal q)
            (avgM (s / 2) x₀)
          ≤ eLpNorm (fun w => v w - c (s / 2)) (ENNReal.ofReal q) (avgM (s / 2) x₀) +
              eLpNorm (fun w => v w - c s) (ENNReal.ofReal q) (avgM (s / 2) x₀) :=
            eLpNorm_sub_le (hvm.sub_const _).aestronglyMeasurable
              (hvm.sub_const _).aestronglyMeasurable hp1
        _ ≤ ENNReal.ofReal (s / 2) * K * ε (s / 2) +
              K * (ENNReal.ofReal s * K * ε s) :=
            add_le_add hle1 ((eLpNorm_avgM_half_le _ hq0 hs0 x₀).trans (mul_le_mul' le_rfl hle2))
        _ ≤ ENNReal.ofReal s * K * S ρ + K * (ENNReal.ofReal s * K * S ρ) :=
            add_le_add (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
              (hεS ρ _ (by linarith) (by linarith)))
              (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hεS ρ s hs0 hsρ)))
        _ = (K + K * K) * ENNReal.ofReal s * S ρ := by ring
    -- the limit of the centers
    have hlimc : Tendsto (fun k : ℕ => c (ρ / 2 ^ k)) atTop (𝓝 a') := by
      have hsk0 : Tendsto (fun k : ℕ => ρ / 2 ^ k) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hsk k).1⟩
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul ρ |>.congr fun k => by rw [one_div, inv_pow, div_eq_mul_inv]
      have hbound : Tendsto (fun s => eLpNorm (fun w => v w - a') (ENNReal.ofReal q) (avgM s x₀) +
          ENNReal.ofReal s * K * ε s) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal s) (𝓝[>] 0) (𝓝 0) := by
          simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have := hd.add (ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const h0 (Or.inr hK))
          (Or.inr ENNReal.zero_ne_top) hε (Or.inr (by simp)))
        simpa using this
      rw [tendsto_iff_edist_tendsto_0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbound.comp hsk0)
        (fun _ => zero_le) fun k => ?_
      obtain ⟨hs0, hsR, -⟩ := hsk k
      set s := ρ / 2 ^ k
      simp only [Function.comp_apply]
      rw [edist_eq_enorm_sub, ← eLpNorm_avgM_const _ hq0 hs0 x₀]
      have he : (fun _ : Sp N => c s - a') = (fun w => v w - a') - fun w => v w - c s := by
        funext w; simp
      rw [he]
      exact (eLpNorm_sub_le (hvm.sub_const _).aestronglyMeasurable
        (hvm.sub_const _).aestronglyMeasurable hp1).trans (by gcongr; exact hc s hs0 hsR)
    have htel := enorm_sub_le_of_dyadic c hρ hstep hlimc
    have he : (fun w => v w - a') = (fun w => v w - c ρ) + fun _ => c ρ - a' := by
      funext w; simp
    rw [he]
    calc eLpNorm ((fun w => v w - c ρ) + fun _ => c ρ - a') (ENNReal.ofReal q) (avgM ρ x₀)
        ≤ eLpNorm (fun w => v w - c ρ) (ENNReal.ofReal q) (avgM ρ x₀) +
            eLpNorm (fun _ : Sp N => c ρ - a') (ENNReal.ofReal q) (avgM ρ x₀) :=
          eLpNorm_add_le (hvm.sub_const _).aestronglyMeasurable aestronglyMeasurable_const hp1
      _ ≤ ENNReal.ofReal ρ * K * S ρ + 2 * (K + K * K) * ENNReal.ofReal ρ * S ρ := by
          rw [eLpNorm_avgM_const _ hq0 hρ x₀]
          gcongr
          · exact (hc ρ hρ hρR).trans (by gcongr; exact hεS ρ ρ hρ le_rfl)
      _ = C' * ENNReal.ofReal ρ * S ρ := by simp only [C']; ring
  -- conclusion
  have hlimS : Tendsto (fun ρ => (C' * S ρ) ^ q) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hS (Or.inr hC')
    rw [mul_zero] at h
    have := ((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos hq0] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimS
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < R / 2)] with ρ hρ
  have he : (fun w => φ w - affineMap (φ x₀) (g x₀) x₀ w) = fun w => v w - a' := by
    funext w; simp only [affineMap, v, a', map_sub, ξ]; abel
  rw [he, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  refine ENNReal.rpow_le_rpow ?_ hq0.le
  calc ENNReal.ofReal ρ⁻¹ * eLpNorm (fun w => v w - a') (ENNReal.ofReal q) (avgM ρ x₀)
      ≤ ENNReal.ofReal ρ⁻¹ * (C' * ENNReal.ofReal ρ * S ρ) := by gcongr; exact hmain ρ hρ.1 hρ.2
    _ = C' * S ρ * (ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal ρ) := by ring
    _ = C' * S ρ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hρ.1.le), inv_mul_cancel₀ hρ.1.ne',
          ENNReal.ofReal_one, mul_one]

/-- **[Ziemer, Theorem 3.4.2]**: the cited result `CitedLpDifferentiability` holds for `O` open
and `1 ≤ p < ∞`, with `a = u(x₀)` (for a suitable representative of `u`). -/
theorem citedLpDifferentiability [NeZero N] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hO : IsOpen O) : CitedLpDifferentiability (m := m) p O := by
  intro u
  set q := p.toReal
  have hq : 1 ≤ q := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hq0 : 0 < q := by linarith
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  have hOm : MeasurableSet O := hO.measurableSet
  have hφ0 : MemLp (O.indicator u.toFun) (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := u.toFun) hOm).2 u.memLp
  have hg0 : MemLp (O.indicator u.grad) (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := u.grad) hOm).2 u.memLp_grad
  set φ := hφ0.1.mk (O.indicator u.toFun)
  have hφe : O.indicator u.toFun =ᵐ[volume] φ := hφ0.1.ae_eq_mk
  have hφm : Measurable φ := hφ0.1.stronglyMeasurable_mk.measurable
  have hφ : MemLp φ (ENNReal.ofReal q) volume := hφ0.ae_eq hφe
  have hweak : HasWeakGrad O φ (O.indicator u.grad) := HasWeakGrad.congr_ae_left u.weak.indicator hφe
  filter_upwards [ae_tendsto_cube_enorm_sub_rpow hq fun K _ => hg0.restrict K,
    ae_tendsto_cube_enorm_sub_rpow hq fun K _ => hφ.restrict K] with x₀ hG hF hx₀
  refine ⟨φ x₀, ?_⟩
  have hmain := lpDiff_at hq hO hφm hφ hg0 hweak hx₀ hG hF
  have hgx : O.indicator u.grad x₀ = u.grad x₀ := indicator_of_mem hx₀ _
  rw [hgx] at hmain
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < R)] with ρ hρ
  have hQO : cube ρ x₀ ⊆ O := by
    rw [cube_eq_ball hρ.1 x₀]; exact (ball_subset_ball (by linarith [hρ.2])).trans hball
  rw [eLpNorm_avgM_rpow _ hq0]
  have hint : ∫⁻ y in cube ρ x₀, ENNReal.ofReal (ρ⁻¹ ^ q) *
      ‖u.toFun y - affX (φ x₀) (u.grad x₀) x₀ y‖ₑ ^ q = ENNReal.ofReal ρ⁻¹ ^ q *
      ∫⁻ y in cube ρ x₀, ‖φ y - affineMap (φ x₀) (u.grad x₀) x₀ y‖ₑ ^ q := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun_ae (isOpen_cube ρ x₀).measurableSet ?_
    filter_upwards [hφe] with y hy hyQ
    rw [← hy, indicator_of_mem (hQO hyQ),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hρ.1.le) hq0.le]
  rw [hint]
  ring

end StochHomog
