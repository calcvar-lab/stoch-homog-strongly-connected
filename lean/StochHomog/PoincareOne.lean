import StochHomog.Compactness
import Homogenization.Mollify

/-!
# The Poincaré inequality in a cube with constant `1`

Proof of the hypothesis `PoincareCube p 1`, i.e. of the inequality (2.11) of the paper,
`∫_{Q_r} |v|ᵖ ≤ rᵖ ∫_{Q_r} |∇v|ᵖ` for `v ∈ W^{1,p}_0(Q_r;ℝᵐ)`, with the norms of the library
`Homogenization` (sup norm on `ℝᵐ`, operator norm on matrices).

The library proves this inequality with the constant `m` (`Homogenization.poincare_cube_W1p0`),
by summing one-dimensional estimates over the `m` components. Here the one-dimensional estimate
is applied to the vector-valued function (`poincare_1d_vec`), which gives the constant `1`; the
passage from Lipschitz functions to `W^{1,p}_0` is the mollification argument of the library
(`poincare_cube_W1p0_one`, adapted from `Homogenization.poincare_cube_W1p0`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Convolution

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- A vector of `ℝᵐ` (sup norm) is bounded by `c` as soon as all its components are. -/
theorem enorm_le_of_forall {v : Tgt m} {c : ℝ≥0∞} (h : ∀ k, ‖v k‖ₑ ≤ c) : ‖v‖ₑ ≤ c := by
  rcases eq_top_or_lt_top c with hc | hc
  · rw [hc]; exact le_top
  lift c to ℝ≥0 using hc.ne
  rw [enorm_eq_nnnorm, ENNReal.coe_le_coe]
  refine pi_nnnorm_le_iff.2 fun k => ?_
  have := h k
  rwa [enorm_eq_nnnorm, ENNReal.coe_le_coe] at this

theorem enorm_apply_le {v : Tgt m} (k : Fin m) : ‖v k‖ₑ ≤ ‖v‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe]
  exact nnnorm_le_pi_nnnorm v k

/-- **One-dimensional Poincaré inequality, vector-valued**: for `f : ℝ → ℝᵐ` with Lipschitz
components vanishing outside `]a,b[`, `∫ |f|ᵖ ≤ (b-a)ᵖ ∫ |f'|ᵖ`, where `f' = (f₁', …, fₘ')`. -/
theorem poincare_1d_vec {f : ℝ → Tgt m} {K : ℝ≥0} (hf : ∀ k, LipschitzWith K fun t => f t k)
    {a b : ℝ} (h0 : ∀ t ∉ Ioo a b, f t = 0) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t, ‖f t‖ₑ ^ p ≤
      ENNReal.ofReal (b - a) ^ p * ∫⁻ t, ‖(fun k => deriv (fun s => f s k) t : Tgt m)‖ₑ ^ p := by
  set D : ℝ → Tgt m := fun t k => deriv (fun s => f s k) t with hD
  set A := ∫⁻ s in Ioc a b, ‖D s‖ₑ
  set V := ENNReal.ofReal (b - a)
  have hp0 : 0 < p := by linarith
  have hDm : Measurable D := measurable_pi_lambda _ fun k => measurable_deriv _
  have hpt : ∀ t, ‖f t‖ₑ ≤ A := by
    intro t
    refine enorm_le_of_forall fun k => ?_
    have hk0 : ∀ s ∉ Ioo a b, (fun s => f s k) s = 0 := fun s hs => by
      simp only [h0 s hs, Pi.zero_apply]
    calc ‖f t k‖ₑ ≤ ∫⁻ s in Ioc a b, ‖deriv (fun s => f s k) s‖ₑ :=
          enorm_le_lintegral_deriv (hf k) hk0 t
      _ ≤ A := lintegral_mono fun s => enorm_apply_le (v := D s) k
  have h1 : ∫⁻ t, ‖f t‖ₑ ^ p ≤ V * A ^ p := by
    calc ∫⁻ t, ‖f t‖ₑ ^ p = ∫⁻ t in Ioo a b, ‖f t‖ₑ ^ p := by
          rw [← lintegral_indicator measurableSet_Ioo]
          congr 1; funext t
          by_cases ht : t ∈ Ioo a b
          · simp [ht]
          · simp [ht, h0 t ht, ENNReal.zero_rpow_of_pos hp0]
      _ ≤ ∫⁻ t in Ioo a b, A ^ p :=
          lintegral_mono fun t => ENNReal.rpow_le_rpow (hpt t) hp0.le
      _ = V * A ^ p := by rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
  set X := ∫⁻ s in Ioc a b, ‖D s‖ₑ ^ p
  have h2 : A ≤ X ^ (1 / p) * V ^ (1 - 1 / p) := by
    have hmeas : AEStronglyMeasurable D (volume.restrict (Ioc a b)) := hDm.aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
      (by simpa using hp) hmeas
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by simp; linarith) ENNReal.ofReal_ne_top, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal hp0.le] at h
    simpa using h
  have hX : X ≤ ∫⁻ t, ‖D t‖ₑ ^ p := setLIntegral_le_lintegral _ _
  by_cases hV : V = 0
  · rw [hV, zero_mul] at h1; exact h1.trans (zero_le)
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ t, ‖f t‖ₑ ^ p ≤ V * A ^ p := h1
    _ ≤ V * (X ^ (1 / p) * V ^ (1 - 1 / p)) ^ p := by gcongr
    _ = V ^ p * X := by
        have e0 : (1 - 1 / p) * p = p - 1 := by field_simp
        have e1 : (X ^ (1 / p) * V ^ (1 - 1 / p)) ^ p = X * V ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            e0, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
        have e2 : V * V ^ (p - 1) = V ^ p := by
          conv_lhs => arg 1; rw [← ENNReal.rpow_one V]
          rw [← ENNReal.rpow_add _ _ hV hVt]; congr 1; ring
        rw [e1, mul_left_comm, e2, mul_comm]
    _ ≤ V ^ p * ∫⁻ t, ‖D t‖ₑ ^ p := by gcongr

/-- **Poincaré's inequality on cubes with constant `1`**, for Lipschitz functions. -/
theorem poincare_cube_one [NeZero N] {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) {ρ : ℝ} {x : Sp N} (h0 : ∀ y ∉ cube ρ x, φ y = 0) :
    ∫⁻ y, ‖φ y‖ₑ ^ p ≤ ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖fderiv ℝ φ y‖ₑ ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hp0 : 0 < p := by linarith
  set e0 : Sp (n + 1) := Pi.single 0 1
  have he0 : ‖e0‖ = 1 := by
    rw [← coe_nnnorm, show ‖e0‖₊ = 1 by simp [e0, Pi.nnnorm_single]]; rfl
  have hφk : ∀ k, LipschitzWith K fun z => φ z k := fun k =>
    LipschitzWith.of_dist_le_mul fun a b => (dist_le_pi_dist (φ a) (φ b) k).trans
      (hφ.dist_le_mul a b)
  -- the vector of the line derivatives of the components
  set Dl : Sp (n + 1) → Tgt m := fun y k => lineDeriv ℝ (fun z => φ z k) y e0 with hDl
  have hDlm : Measurable Dl :=
    measurable_pi_lambda _ fun k => measurable_lineDeriv (hφk k).continuous
  have hstep : ∫⁻ y, ‖φ y‖ₑ ^ p ≤ ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖Dl y‖ₑ ^ p := by
    have hmeas1 : Measurable fun y => ‖φ y‖ₑ ^ p := (hφ.continuous.enorm.measurable).pow_const p
    have hmeas2 : Measurable fun y => ‖Dl y‖ₑ ^ p := hDlm.enorm.pow_const p
    rw [lintegral_split0 _ hmeas1, lintegral_split0 _ hmeas2, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun x' => ?_
    set g : ℝ → Tgt m := fun t => φ (split0.symm (t, x')) with hg
    have hgk : ∀ k, LipschitzWith (K * ‖e0‖₊) fun t => g t k := fun k =>
      (hφk k).comp (lipschitzWith_split0_symm x')
    have hg0 : ∀ t ∉ Ioo (x 0 - ρ / 2) (x 0 + ρ / 2), g t = 0 := by
      intro t ht
      have : split0.symm (t, x') ∉ cube ρ x := fun h => ht (by
        have := h 0 (mem_univ 0); rwa [split0_symm_apply_zero] at this)
      exact h0 _ this
    have hderiv : ∀ t, (fun k => deriv (fun s => g s k) t : Tgt m) = Dl (split0.symm (t, x')) := by
      intro t; funext k
      have h := deriv_comp_add_const (f := fun s => g s k) (a := t) (x := 0)
      rw [zero_add] at h
      change deriv (fun s => g s k) t = lineDeriv ℝ (fun z => φ z k) (split0.symm (t, x')) e0
      rw [lineDeriv, ← h]
      congr 1; funext s
      change φ (split0.symm (s + t, x')) k = _
      rw [add_comm s t, split0_symm_add]
    have := poincare_1d_vec hgk hg0 hp
    simp only [hderiv, show x 0 + ρ / 2 - (x 0 - ρ / 2) = ρ by ring] at this
    exact this
  -- a.e., the vector of line derivatives is bounded by the full derivative
  have hline : ∀ᵐ y, ‖Dl y‖ₑ ^ p ≤ ‖fderiv ℝ φ y‖ₑ ^ p := by
    filter_upwards [hφ.ae_differentiableAt (μ := volume)] with y hy
    refine ENNReal.rpow_le_rpow (enorm_le_of_forall fun k => ?_) hp0.le
    have hd : HasFDerivAt (fun z => φ z k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (fderiv ℝ φ y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt.comp y
        hy.hasFDerivAt
    change ‖lineDeriv ℝ (fun z => φ z k) y e0‖ₑ ≤ _
    rw [(hd.hasLineDerivAt e0).lineDeriv, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp
          (fderiv ℝ φ y)) e0‖ = ‖fderiv ℝ φ y e0 k‖ := rfl
      _ ≤ ‖fderiv ℝ φ y e0‖ := norm_le_pi_norm _ k
      _ ≤ ‖fderiv ℝ φ y‖ * ‖e0‖ := (fderiv ℝ φ y).le_opNorm e0
      _ = ‖fderiv ℝ φ y‖ := by rw [he0, mul_one]
  exact hstep.trans (mul_le_mul_right (lintegral_mono_ae hline) _)

theorem poincare_cube_W1p0_one [NeZero N] {p ρ : ℝ} (hp : 1 ≤ p)
    {x : Sp N} {φg : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (h : φg ∈ W1p0 (ENNReal.ofReal p) (cube ρ x)) :
    ∫⁻ y, ‖φg.1 y‖ₑ ^ p ≤
      (1 : ℝ≥0∞) * ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p := by
  rcases h with ⟨hzero, hφ, hgrad, hweak⟩
  have hp0 : 0 < p := by linarith
  by_cases hρ : 0 < ρ
  · let η : ℕ → ContDiffBump (0 : Sp N) := fun n =>
      ⟨1 / (n + 1 : ℝ), 2 / (n + 1 : ℝ), by positivity, by
        have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        exact (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hn)⟩
    have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
      have hn : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
        apply Filter.tendsto_atTop.2
        intro b
        filter_upwards [Filter.eventually_ge_atTop b] with n hn
        exact le_trans hn (Nat.le_add_right n 1)
      have h' := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hn
      convert h' using 1
      funext n
      simp [η, Nat.cast_add]
    have hη' : ∀ᶠ n in atTop, (η n).rOut ≤ 2 * (η n).rIn := by
      filter_upwards with n
      simp [η, div_eq_mul_inv]
    have hconv := W1p0.ae_tendsto_convolution_function hp
      (show (φg : (Sp N → Tgt m) × (Sp N → Mat m N)) ∈
        W1p0 (ENNReal.ofReal p) (cube ρ x) from ⟨hzero, hφ, hgrad, hweak⟩)
      η hη hη'
    let f : ℕ → Sp N → Tgt m := fun n =>
      ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φg.1)
    have hfatou := lintegral_liminf_le (μ := volume) (u := atTop) (fun n => by
      obtain ⟨K, hK, _⟩ := W1p0.exists_lipschitz_convolution hp
        (show (φg : (Sp N → Tgt m) × (Sp N → Mat m N)) ∈
          W1p0 (ENNReal.ofReal p) (cube ρ x) from ⟨hzero, hφ, hgrad, hweak⟩) (η n)
      exact ((hK.continuous.enorm).measurable.pow_const p))
    have hpoint : ∀ᵐ y ∂volume,
        Filter.liminf (fun n => ‖f n y‖ₑ ^ p) atTop = ‖φg.1 y‖ₑ ^ p := by
      filter_upwards [hconv] with y hy
      have hcont : Continuous (fun z : Tgt m => ‖z‖ ^ p) :=
        (Real.continuous_rpow_const hp0.le).comp continuous_norm
      have ht := hcont.continuousAt.tendsto.comp hy
      have ht' : Tendsto (fun n => ENNReal.ofReal (‖f n y‖ ^ p)) atTop
          (𝓝 (ENNReal.ofReal (‖φg.1 y‖ ^ p))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
      have heq (n : ℕ) : ‖f n y‖ₑ ^ p = ENNReal.ofReal (‖f n y‖ ^ p) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have hlim : Filter.liminf (fun n => ENNReal.ofReal (‖f n y‖ ^ p)) atTop =
          ENNReal.ofReal (‖φg.1 y‖ ^ p) := ht'.liminf_eq
      rw [show (fun n => ‖f n y‖ₑ ^ p) = fun n => ENNReal.ofReal (‖f n y‖ ^ p) from
        funext heq, hlim]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hfatou' : ∫⁻ y, ‖φg.1 y‖ₑ ^ p ≤
        Filter.liminf (fun n => ∫⁻ y, ‖f n y‖ₑ ^ p) atTop := by
      calc
        ∫⁻ y, ‖φg.1 y‖ₑ ^ p = ∫⁻ y, Filter.liminf (fun n => ‖f n y‖ₑ ^ p) atTop :=
          lintegral_congr_ae (hpoint.mono fun y hy => hy.symm)
        _ ≤ Filter.liminf (fun n => ∫⁻ y, ‖f n y‖ₑ ^ p) atTop := hfatou
    have hbound (n : ℕ) : ∫⁻ y, ‖f n y‖ₑ ^ p ≤
        (1 : ℝ≥0∞) * ENNReal.ofReal (ρ + 2 * (η n).rOut) ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p := by
      obtain ⟨K, hK, hzeroConv⟩ := W1p0.exists_lipschitz_convolution hp
        (show (φg : (Sp N → Tgt m) × (Sp N → Mat m N)) ∈
          W1p0 (ENNReal.ofReal p) (cube ρ x) from ⟨hzero, hφ, hgrad, hweak⟩) (η n)
      have hP := poincare_cube_one hp hK hzeroConv
      have hderiv := W1p0.fderiv_convolution_eq_convolution_grad hp
        (show (φg : (Sp N → Tgt m) × (Sp N → Mat m N)) ∈
          W1p0 (ENNReal.ofReal p) (cube ρ x) from ⟨hzero, hφ, hgrad, hweak⟩) (η n)
      have hcontract := W1p0.convolution_lintegral_norm_rpow_le hp hgrad (η n)
      have hcontract' : ∫⁻ y, ‖fderiv ℝ (f n) y‖ₑ ^ p ≤
          ∫⁻ y, ‖φg.2 y‖ₑ ^ p :=
        (lintegral_congr fun y => by rw [hderiv y]).trans_le hcontract
      calc
        ∫⁻ y, ‖f n y‖ₑ ^ p ≤
            ((1 : ℝ≥0∞) * ENNReal.ofReal (ρ + 2 * (η n).rOut) ^ p) *
              ∫⁻ y, ‖fderiv ℝ (f n) y‖ₑ ^ p := by
          simpa [f, mul_assoc] using hP
        _ ≤ ((1 : ℝ≥0∞) * ENNReal.ofReal (ρ + 2 * (η n).rOut) ^ p) *
              ∫⁻ y, ‖φg.2 y‖ₑ ^ p :=
          mul_le_mul_of_nonneg_left hcontract' (by positivity)
        _ = (1 : ℝ≥0∞) * ENNReal.ofReal (ρ + 2 * (η n).rOut) ^ p *
              ∫⁻ y, ‖φg.2 y‖ₑ ^ p := by ring
    have hEfinite : (∫⁻ y, ‖φg.2 y‖ₑ ^ p) ≠ ⊤ := by
      have hpENN0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
      have hInt' := hgrad.integrable_norm_rpow hpENN0 ENNReal.ofReal_ne_top
      have hInt : Integrable (fun y => ‖φg.2 y‖ ^ p) volume := by
        simpa [ENNReal.toReal_ofReal hp0.le] using hInt'
      have hEq : (∫⁻ y, ‖φg.2 y‖ₑ ^ p) =
          ENNReal.ofReal (∫ y, ‖φg.2 y‖ ^ p) := by
        calc
          ∫⁻ y, ‖φg.2 y‖ₑ ^ p = ∫⁻ y, ENNReal.ofReal (‖φg.2 y‖ ^ p) := by
            apply lintegral_congr
            intro y
            rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ofReal_norm]
          _ = ENNReal.ofReal (∫ y, ‖φg.2 y‖ ^ p) :=
            (ofReal_integral_eq_lintegral_ofReal hInt
              (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)).symm
      rw [hEq]
      exact ENNReal.ofReal_ne_top
    let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((ρ + 2 * (η n).rOut) ^ p)
    have hc : Tendsto c atTop (𝓝 (ENNReal.ofReal ρ ^ p)) := by
      have hr : Tendsto (fun n : ℕ => ρ + 2 * (η n).rOut) atTop (𝓝 ρ) := by
        have := hη.const_mul 2
        simpa [η] using tendsto_const_nhds.add this
      have hpow : Continuous (fun z : ℝ => z ^ p) := Real.continuous_rpow_const hp0.le
      have hlim := (ENNReal.continuous_ofReal.comp hpow).continuousAt.tendsto.comp hr
      change Tendsto (fun n => ENNReal.ofReal ((ρ + 2 * (η n).rOut) ^ p)) atTop
        (𝓝 (ENNReal.ofReal (ρ ^ p))) at hlim
      simpa only [← ENNReal.ofReal_rpow_of_nonneg hρ.le hp0.le] using hlim
    have hprod : Tendsto (fun n => c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) atTop
        (𝓝 (ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p)) := by
      have hcfinite : ENNReal.ofReal ρ ^ p ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
      exact (ENNReal.tendsto_mul (a := ENNReal.ofReal ρ ^ p)
        (b := ∫⁻ y, ‖φg.2 y‖ₑ ^ p) (Or.inr hEfinite) (Or.inr hcfinite)).comp
        (hc.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫⁻ y, ‖φg.2 y‖ₑ ^ p)
          atTop (𝓝 (∫⁻ y, ‖φg.2 y‖ₑ ^ p))))
    have hlim : Filter.liminf (fun n => c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) atTop =
        ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p := hprod.liminf_eq
    have hlimBound : Filter.liminf (fun n => ∫⁻ y, ‖f n y‖ₑ ^ p) atTop ≤
        Filter.liminf (fun n => (1 : ℝ≥0∞) * c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => by
        have hb := hbound n
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at hb
        simpa [c, mul_assoc] using hb)
    have hmlim : Filter.liminf (fun n => (1 : ℝ≥0∞) * c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) atTop =
        (1 : ℝ≥0∞) * (ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) := by
      have hmfinite : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      have htargetFinite : ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
          hEfinite
      have := (ENNReal.tendsto_mul (a := (1 : ℝ≥0∞))
        (b := ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p)
        (Or.inr htargetFinite) (Or.inr hmfinite)).comp
          ((tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 (1 : ℝ≥0∞))).prodMk_nhds hprod)
      change Tendsto (fun n => (1 : ℝ≥0∞) * (c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p)) atTop
        (𝓝 ((1 : ℝ≥0∞) * (ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p))) at this
      simpa [mul_assoc] using this.liminf_eq
    calc
      ∫⁻ y, ‖φg.1 y‖ₑ ^ p ≤ Filter.liminf (fun n => ∫⁻ y, ‖f n y‖ₑ ^ p) atTop := hfatou'
      _ ≤ (1 : ℝ≥0∞) * (ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) := by
        calc
          _ ≤ Filter.liminf (fun n => (1 : ℝ≥0∞) * c n * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) atTop := hlimBound
          _ = (1 : ℝ≥0∞) * (ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p) := hmlim
      _ = (1 : ℝ≥0∞) * ENNReal.ofReal ρ ^ p * ∫⁻ y, ‖φg.2 y‖ₑ ^ p := by ring
  · have hcube : cube ρ x = ∅ := by
      ext y
      rw [cube, Set.mem_pi]
      simp only [Set.mem_univ, Set.mem_empty_iff_false, iff_false]
      intro hy
      have hN : 0 < N := NeZero.pos N
      have hmem := hy ⟨0, hN⟩ trivial
      linarith [hmem.1, hmem.2]
    have hzeroAll : ∀ y, φg.1 y = 0 := fun y => hzero y (by simp [hcube])
    simp [hzeroAll, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hρ),
      ENNReal.zero_rpow_of_pos hp0]

/-- The hypothesis `PoincareCube p 1` holds: the Poincaré inequality (2.11) of the paper, with the
constant `1`. -/
theorem poincareCube_one [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    PoincareCube (N := N) (m := m) p 1 := by
  intro r y₀ w hw
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    rwa [ENNReal.toReal_one] at this
  have hpp : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  exact poincare_cube_W1p0_one (N := N) (m := m) hp1 (x := y₀) (ρ := r) (φg := w)
    (by rw [hpp]; exact hw)

/-- **Lemma 2.8** (`Lemma-Poincare-Perforated`), exactly as in the paper: if `(C₂^ω)` holds, with
constants `C` and `c`, then for every `ε > 0`, every cube `Q = Q_ρ(x₀) ⊂ O` and every
`w ∈ W^{1,p}_0(Q;ℝᵐ)`, `∫_{O_ε ∩ Q} |w|ᵖ ≤ Cᵖ (ρ + 2cε)ᵖ ∫_{O_ε ∩ Q} |∇w|ᵖ`, eq. (2.10). -/
theorem poincare_perforated' [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {O : Set (Sp N)} (hO : IsOpen O) {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O)
    (hOe : ∀ ε, MeasurableSet (Oe ε)) (hC2 : HasLocalExtension (m := m) p O Oe hsub) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∀ (ρ : ℝ) (x₀ : Sp N),
      cube ρ x₀ ⊆ O → ∀ w : (Sp N → Tgt m) × (Sp N → Mat m N), w ∈ W1p0ae p (cube ρ x₀) →
        ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ p.toReal ≤
          (C : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal (ρ + 2 * c * ε) ^ p.toReal *
            ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ p.toReal := by
  obtain ⟨C, hC, c, hc, h⟩ := poincare_perforated_of_C2 hp hO hsub hOe hC2 (poincareCube_one hp)
  refine ⟨C, hC, c, hc, fun ε hε ρ x₀ hQ w hw => (h ε hε ρ x₀ hQ w hw).trans (le_of_eq ?_)⟩
  ring

end StochHomog
