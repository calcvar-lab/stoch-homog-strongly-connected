import StochHomog.Theorem33
import Homogenization.Jensen

/-!
# The quasiconvexification `𝒵W`, the class `Λ` and the hypotheses of the second theorem

* `Ycube = ]0,1[ᴺ` and `W1inf0 U = W^{1,∞}_0(U;ℝᵐ)`: Lipschitz functions vanishing off `U`
  (the Lipschitz representative extended by `0`, as in the proof of Proposition A.14);
* `Zenv L x ξ = 𝒵L(x,ξ) = inf { ∫_{]0,1[ᴺ} L(x, ξ + ∇φ(y)) dy : φ ∈ W^{1,∞}_0(]0,1[ᴺ;ℝᵐ) }`, eq. (1.3);
* `InClassLambda λ`: Definition 3.5 (`Def-Class-Lambda`);
* Remark A.7 (`Appendix-Remark-Equiv-Coercivity-ZL`): (R₁) implies `𝒵L ≥ α|ξ|ᵖ`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `]0,1[ᴺ`. -/
def Ycube : Set (Sp N) := cube 1 (fun _ => 1 / 2)

theorem volume_Ycube : volume (Ycube : Set (Sp N)) = 1 := by
  rw [Ycube, volume_cube]; simp

/-- `W^{1,∞}_0(U;ℝᵐ)`: Lipschitz functions vanishing off `U`. -/
def W1inf0 (U : Set (Sp N)) : Set (Sp N → Tgt m) :=
  {φ | (∃ K : ℝ≥0, LipschitzWith K φ) ∧ ∀ y ∉ U, φ y = 0}

/-- **The quasiconvexification** `𝒵L(x,ξ)`, eq. (1.3) (`Quasiconvexication-Envelope-Def`). -/
noncomputable def Zenv (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1inf0 Ycube : Set (Sp N → Tgt m)), ∫⁻ y in Ycube, L x (ξ + fderiv ℝ φ y)

/-- **Definition 3.5** (`Def-Class-Lambda`): `λ ∈ L^∞(ℝᴺ;[0,∞[)` with property (P): for every
bounded open `U` with `𝓛ᴺ(∂U) = 0` and every `δ ∈ ]0,δ₀]`, there is a compact `K_δ ⊆ Ū` with
`𝓛ᴺ(∂K_δ) = 0`, `𝓛ᴺ(Ū ∖ K_δ) < δ` and `λ|_{K_δ}` continuous. -/
def InClassLambda (lam : Sp N → ℝ) : Prop :=
  MemLp lam ⊤ volume ∧ (∀ x, 0 ≤ lam x) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ U : Set (Sp N), IsOpen U → Bornology.IsBounded U → volume (frontier U) = 0 →
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ K : Set (Sp N), IsCompact K ∧ K ⊆ closure U ∧
        volume (frontier K) = 0 ∧ volume (closure U \ K) < ENNReal.ofReal δ ∧ ContinuousOn lam K

/-- The inequality of (C₆) and (R₃):
`L(x₁,ξ) ≤ |λ(x₁) - λ(x₂)|(1 + L(x₂,ξ)) + L(x₂,ξ)`. -/
def LambdaContinuity (L : Sp N → Mat m N → ℝ≥0∞) (lam : Sp N → ℝ) : Prop :=
  ∀ x₁ x₂ ξ, L x₁ ξ ≤ ENNReal.ofReal |lam x₁ - lam x₂| * (1 + L x₂ ξ) + L x₂ ξ

/-! ### `∫_Y ∇φ = 0` for `φ ∈ W^{1,∞}_0(Y)` -/

/-- `∫_{ℝᴺ} ∂_v f = 0` for a Lipschitz `f` vanishing off a bounded set (integration by parts
against a plateau function, as in the library `Homogenization`, `sum_volume_smul_eq_zero`). -/
theorem integral_lineDeriv_eq_zero {U : Set (Sp N)} (hUb : Bornology.IsBounded U)
    {f : Sp N → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hf0 : ∀ y ∉ U, f y = 0) (v : Sp N) :
    ∫ y, lineDeriv ℝ f y v = 0 := by
  obtain ⟨R, hR⟩ := hUb.closure.exists_norm_le
  have F0 : ∀ y, y ∉ closure U → f =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    exact hf0 z fun h => hz (subset_closure h)
  have hIBP := hf.integral_lineDeriv_mul_eq (μ := volume) (lipschitzWith_plateau R)
    (hasCompactSupport_plateau R) v
  have hR' : (fun y => lineDeriv ℝ (plateau R) y (-v) * f y) = fun _ => 0 := by
    funext y
    by_cases hy : y ∈ closure U
    · rw [lineDeriv_eq_zero_of_eventuallyEq_const (plateau_eventuallyEq_one (hR y hy)), zero_mul]
    · rw [(F0 y hy).eq_of_nhds, mul_zero]
  have hL' : (fun y => lineDeriv ℝ f y v * plateau R y) = fun y => lineDeriv ℝ f y v := by
    funext y
    by_cases hy : y ∈ closure U
    · rw [(plateau_eventuallyEq_one (hR y hy)).eq_of_nhds, mul_one]
    · rw [lineDeriv_eq_zero_of_eventuallyEq_const (F0 y hy), zero_mul]
  rw [hR', hL', integral_zero] at hIBP
  exact hIBP

/-- `∫_Y ∇φ = 0` for `φ ∈ W^{1,∞}_0(Y;ℝᵐ)` (`φ = 0` on `∂Y`). -/
theorem setIntegral_fderiv_eq_zero {φ : Sp N → Tgt m} (hφ : φ ∈ (W1inf0 Ycube : Set _)) :
    ∫ y in Ycube, fderiv ℝ φ y = 0 := by
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  have hYb : Bornology.IsBounded (Ycube : Set (Sp N)) := isBounded_cube _ _
  have hint : Integrable (fderiv ℝ φ) (volume.restrict Ycube) := by
    have : IsFiniteMeasure (volume.restrict (Ycube : Set (Sp N))) :=
      ⟨by simpa using hYb.measure_lt_top⟩
    refine Integrable.of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
      (Eventually.of_forall fun y => norm_fderiv_le_of_lipschitz ℝ hK)
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  rw [ContinuousLinearMap.integral_apply hint]
  have hint' : Integrable (fun y => fderiv ℝ φ y v) (volume.restrict Ycube) :=
    hint.apply_continuousLinearMap v
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
    hint'
  simp only [ContinuousLinearMap.proj_apply] at hcomp
  rw [← hcomp]
  simp only [ContinuousLinearMap.zero_apply, Pi.zero_apply]
  set f : Sp N → ℝ := fun y => φ y k
  have hf : LipschitzWith K f :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_le_pi_dist (φ x) (φ y) k).trans
      (hK.dist_le_mul x y)
  have hf0 : ∀ y ∉ (Ycube : Set (Sp N)), f y = 0 := fun y hy => by simp [f, h0 y hy]
  -- `∂_v f = (∇φ)(v)ₖ` a.e. (Rademacher)
  have hae : (fun y => fderiv ℝ φ y v k) =ᵐ[volume] fun y => lineDeriv ℝ f y v := by
    filter_upwards [hK.ae_differentiableAt] with y hy
    have hd : HasFDerivAt f ((ContinuousLinearMap.proj k).comp (fderiv ℝ φ y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt.comp y
        hy.hasFDerivAt
    rw [(hd.hasLineDerivAt v).lineDeriv]
    rfl
  -- the integrand vanishes a.e. off `Y`
  have hoff : ∀ᵐ y ∂volume, y ∉ (Ycube : Set (Sp N)) → fderiv ℝ φ y v k = 0 := by
    have hfr : volume (frontier (Ycube : Set (Sp N))) = 0 := volume_frontier_cube _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfr] with y hyf hyY
    have hyc : y ∉ closure (Ycube : Set (Sp N)) := fun h =>
      hyf ⟨h, by rw [Ycube, (isOpen_cube _ _).interior_eq]; exact hyY⟩
    have hloc : φ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
      exact h0 z fun h => hz (subset_closure h)
    rw [hloc.fderiv_eq]; simp
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hoff, integral_congr_ae hae]
  exact integral_lineDeriv_eq_zero (isBounded_cube _ _) hf hf0 v

/-- **Remark A.7 (`Appendix-Remark-Equiv-Coercivity-ZL`)**: if `α|ξ|ᵖ ≤ L(x,ξ)` then
`α|ξ|ᵖ ≤ 𝒵L(x,ξ)` (Jensen's inequality and `∫_Y ∇φ = 0`). -/
theorem le_Zenv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {α : ℝ}
    {L : Sp N → Mat m N → ℝ≥0∞} (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ L x ξ)
    (x : Sp N) (ξ : Mat m N) : ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv L x ξ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine le_iInf₂ fun φ hφ => ?_
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  have hYb : Bornology.IsBounded (Ycube : Set (Sp N)) := isBounded_cube _ _
  have : IsProbabilityMeasure (volume.restrict (Ycube : Set (Sp N))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Ycube]⟩
  set G : Sp N → Mat m N := fun y => ξ + fderiv ℝ φ y
  have hGm : AEStronglyMeasurable G (volume.restrict Ycube) :=
    (aestronglyMeasurable_const.add (measurable_fderiv ℝ φ).aestronglyMeasurable)
  have hint : Integrable (fderiv ℝ φ) (volume.restrict Ycube) :=
    Integrable.of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
      (Eventually.of_forall fun y => norm_fderiv_le_of_lipschitz ℝ hK)
  -- `ξ = ∫_Y (ξ + ∇φ)`
  have hξ : ∫ y in Ycube, G y = ξ := by
    rw [integral_add (integrable_const ξ) hint, setIntegral_fderiv_eq_zero ⟨⟨K, hK⟩, h0⟩,
      add_zero, integral_const, measureReal_def, Measure.restrict_apply_univ, volume_Ycube,
      ENNReal.toReal_one, one_smul]
  -- `|ξ| ≤ ‖G‖_{L¹(Y)} ≤ ‖G‖_{Lᵖ(Y)}`
  have h1 : ‖ξ‖ₑ ≤ eLpNorm G p (volume.restrict Ycube) := by
    calc ‖ξ‖ₑ = ‖∫ y in Ycube, G y‖ₑ := by rw [hξ]
      _ ≤ ∫⁻ y in Ycube, ‖G y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm G 1 (volume.restrict Ycube) := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm G p (volume.restrict Ycube) :=
          eLpNorm_le_eLpNorm_of_exponent_le hp1 hGm
  have h2 : ‖ξ‖ₑ ^ p.toReal ≤ ∫⁻ y in Ycube, ‖G y‖ₑ ^ p.toReal := by
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp]
    exact ENNReal.rpow_le_rpow h1 hpr.le
  calc ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal
      ≤ ENNReal.ofReal α * ∫⁻ y in Ycube, ‖G y‖ₑ ^ p.toReal :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∫⁻ y in Ycube, ENNReal.ofReal α * ‖G y‖ₑ ^ p.toReal :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y in Ycube, L x (ξ + fderiv ℝ φ y) := lintegral_mono fun y => hR1 x _

end StochHomog
