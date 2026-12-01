import StochHomog.Prop316
import StochHomog.GammaLsc

/-!
# Proposition 3.17 (b): `W_hom(ω,·)` is quasiconvex

As in the paper: `W_hom(ω,·)` is continuous (by the Lipschitz-type estimate of Step 2), the
`Γ`-limit `u ↦ ∫_O W_hom(ω,∇u)` is lower semicontinuous for the `Lᵖ(O)`-convergence
(`GammaLimsupOe_le_liminf`), hence `W_hom(ω,·)` is quasiconvex by the cited result
`CitedLscQuasiconvex` ([Dacorogna], lower semicontinuity implies quasiconvexity; the paper
leaves the precise reference to be given).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- Quasiconvexity (in the sense of Morrey, tested on the unit cube). -/
def Quasiconvex (f : Mat m N → ℝ≥0∞) : Prop :=
  ∀ ξ, ∀ φ ∈ (W1inf0 Ycube : Set (Sp N → Tgt m)), f ξ ≤ ∫⁻ y in Ycube, f (ξ + fderiv ℝ φ y)

variable (N m) in
/-- **Cited result** ([Dacorogna]): a continuous integrand with `p`-growth whose integral
functional is lower semicontinuous for the `Lᵖ(O)`-convergence of `W^{1,p}(O)` functions (in
particular, weakly lower semicontinuous in `W^{1,p}`) is quasiconvex. -/
def CitedLscQuasiconvex (p : ℝ≥0∞) : Prop :=
  ∀ O : Set (Sp N), IsOpen O → Bornology.IsBounded O → O.Nonempty →
    ∀ f : Mat m N → ℝ≥0∞, Continuous f →
    (∃ β : ℝ, ∀ ξ, f ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) →
    (∀ (u : W1p N m p O) (us : ℕ → W1p N m p O),
      Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O)) atTop (𝓝 0) →
      ∫⁻ x in O, f (u.grad x) ≤ liminf (fun n => ∫⁻ x in O, f ((us n).grad x)) atTop) →
    Quasiconvex f

/-- The `Γ`-limit is lower semicontinuous for the `Lᵖ(O)`-convergence. -/
theorem gammaLimit_lsc {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)} {Oe : ℝ → Set (Sp N)}
    (hsub : ∀ ε, Oe ε ⊆ O) {I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞} {F : W1p N m p O → ℝ≥0∞}
    (hΓ : GammaConvergesOe I F) (u : W1p N m p O) (us : ℕ → W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O)) atTop
      (𝓝 0)) :
    F u ≤ liminf (fun n => F (us n)) atTop := by
  have heq : ∀ v, GammaLimsupOe I v = F v := fun v =>
    le_antisymm (hΓ v).2 ((hΓ v).1.trans (GammaLiminfOe_le_GammaLimsupOe I v))
  simpa [heq] using GammaLimsupOe_le_liminf hsub I u us hconv

/-- The modulus bound on the limits `ℓ(ξ)` of the ratios, hence the continuity of
`ξ ↦ W_lim(ω,x,ξ)` (eq. (`EquaTiON1`) with `η → 0`). -/
theorem abs_limit_sub_le {Ee : Ω → Set (Sp N)} {p : ℝ≥0∞} {V : Ω → Sp N → Mat m N → ℝ≥0∞}
    {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 ≤ β) (hq : 1 ≤ p.toReal) {ω : Ω}
    (h1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ V ω x ξ)
    (h2 : ∀ x ξ, V ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (h3 : ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (x : Sp N) {ξ ζ : Mat m N} {a b : ℝ}
    (ha : Tendsto (Sratio p V Ee ξ ω 1 x) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (Sratio p V Ee ζ ω 1 x) (𝓝[>] 0) (𝓝 b)) :
    |a - b| ≤ max (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ) := by
  refine le_of_tendsto (ha.sub hb).abs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have hV : 0 < volume.real (cube (1 / ε) (ε⁻¹ • x)) :=
    ENNReal.toReal_pos (volume_cube_pos (div_pos one_pos hε0) _).ne' (volume_cube_ne_top _ _)
  have hab := abs_SxiR_sub_le hL hα hβ hq V Ee h1 h2 h3 ξ ζ (isBounded_cube (1 / ε) (ε⁻¹ • x))
  unfold Sratio
  rw [← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
  exact hab

/-- **Proposition 3.17 (b)** (`Prop-Properties-Whom`): for a.e. `ω`, `W_lim(ω,x,·)`
(= `W_hom(ω,·)` a.s. for each `ξ`) is quasiconvex. -/
theorem prop316_quasiconvex [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (hQC : CitedLscQuasiconvex N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p W (E S.toZAction H) ξ A) P) :
    ∀ᵐ ω ∂P, ∀ x ∈ O,
      Quasiconvex (fun ξ => HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  obtain ⟨hA, -⟩ := stochasticHomogenization hAK hp hCE hBL hOo hOb hR hML hZ S hHY hH0 hH1 W
    hWm hα hβ hL hI0 hI1 hI2 hI3 hSm
  obtain ⟨hlim, -⟩ := homog_limit hAK hp hOo hOb S hHY W hα hβ hL hI0 hI1 hI2 hI3 hSm
  filter_upwards [hA, hlim, hI1, hI2, hI3] with ω hAω hℓ h1 h2 h3 x₀ hx₀
  choose ℓ hT hH using hℓ
  set f := fun ξ => HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x₀ ξ
  -- continuity
  have hfℓ : ∀ ξ, f ξ = ENNReal.ofReal (ℓ ξ) := fun ξ => (hH ξ x₀ hx₀).1
  have hℓc : Continuous ℓ := by
    rw [Metric.continuous_iff]
    intro ξ e he
    have hc := ((continuous_lipMod_right L α β p.toReal (by linarith) ξ).max
      (continuous_lipMod_left L α β p.toReal (by linarith) ξ)).continuousAt (x := ξ)
    have h0 : max (lipMod L α β p.toReal ξ ξ) (lipMod L α β p.toReal ξ ξ) = 0 := by
      simp [lipMod]
    rw [ContinuousAt, h0] at hc
    obtain ⟨d, hd, hdd⟩ := Metric.tendsto_nhds_nhds.1 hc (e / 2) (by positivity)
    refine ⟨d, hd, fun ζ hζ => ?_⟩
    have hle := abs_limit_sub_le hL hα hβ hq h1 h2 h3 x₀ (hT ζ x₀ hx₀ 1 one_pos)
      (hT ξ x₀ hx₀ 1 one_pos)
    have := hdd hζ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_of_le_left
      (lipMod_nonneg hL hα hβ _ _))] at this
    rw [Real.dist_eq]
    calc |ℓ ζ - ℓ ξ| ≤ max (lipMod L α β p.toReal ζ ξ) (lipMod L α β p.toReal ξ ζ) := hle
      _ = max (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ) := max_comm _ _
      _ < e := by linarith
  have hfc : Continuous f := by
    have : f = fun ξ => ENNReal.ofReal (ℓ ξ) := funext hfℓ
    rw [this]; exact ENNReal.continuous_ofReal.comp hℓc
  -- the `Γ`-limit is `∫_O f(∇u)`
  have hF : ∀ v : W1p N m p O,
      ∫⁻ x in O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x (v.grad x) =
        ∫⁻ x in O, f (v.grad x) :=
    fun v => setLIntegral_congr_fun hOo.measurableSet fun x hx => hAω.2 _ x hx x₀ hx₀
  refine hQC O hOo hOb ⟨x₀, hx₀⟩ f hfc ⟨β, fun ξ => HupperLim_le_growth (fun ε y ξ => h2 _ ξ) x₀ ξ⟩
    fun v vs hconv => ?_
  have := gammaLimit_lsc (fun _ => sdiff_subset) hAω.1 v vs hconv
  simpa only [hF] using this

/-- **Remark 3.20**, part (b): the `W_hom` of Theorem 3.19 is quasiconvex. -/
theorem remark318_quasiconvex [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (hRel : CitedSingularRelaxation N m p) (hZL : CitedZLipschitz N m p)
    (hQC : CitedLscQuasiconvex N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI4 : ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ω) lam)
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p (fun ω => Zenv (W ω)) (E S.toZAction H) ξ A) P)
    (hZm : ∀ᵐ ω ∂P, ∀ ε, MeasurableEnough (Zenv (Wscaled W ω ε))) :
    ∀ᵐ ω ∂P, ∀ x ∈ O, Quasiconvex (fun ξ =>
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  obtain ⟨L, hL, hLip⟩ := hZL β hβ.le
  have hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (W ω) x ξ ≤ Zenv (W ω) x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))) :=
    hIZ2.mono fun ω h => hLip (W ω) (hWm ω) h
  have hI1' : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv (W ω) x ξ :=
    hI1.mono fun ω h => le_Zenv hp h
  obtain ⟨hA, -⟩ := stochasticHomogenizationSingular hAK hp hCE hBL hRel hZL hOo hOb hR hML hZ
    S hHY hH0 hH1 W hWm hα hβ hI0 hI1 hIZ2 hI4 hSm hZm
  obtain ⟨hlim, -⟩ := homog_limit hAK hp hOo hOb S hHY (fun ω => Zenv (W ω)) hα hβ.le hL
    (hI0.mono fun ω h => Zenv_stationary S h) hI1' hIZ2 hI3 hSm
  filter_upwards [hA, hlim, hI1', hIZ2, hI3] with ω hAω hℓ h1 h2 h3 x₀ hx₀
  choose ℓ hT hH using hℓ
  set f := fun ξ => HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x₀ ξ
  have hfℓ : ∀ ξ, f ξ = ENNReal.ofReal (ℓ ξ) := fun ξ => (hH ξ x₀ hx₀).1
  have hℓc : Continuous ℓ := by
    rw [Metric.continuous_iff]
    intro ξ e he
    have hc := ((continuous_lipMod_right L α β p.toReal (by linarith) ξ).max
      (continuous_lipMod_left L α β p.toReal (by linarith) ξ)).continuousAt (x := ξ)
    have h0 : max (lipMod L α β p.toReal ξ ξ) (lipMod L α β p.toReal ξ ξ) = 0 := by
      simp [lipMod]
    rw [ContinuousAt, h0] at hc
    obtain ⟨d, hd, hdd⟩ := Metric.tendsto_nhds_nhds.1 hc (e / 2) (by positivity)
    refine ⟨d, hd, fun ζ hζ => ?_⟩
    have hle := abs_limit_sub_le (V := fun ω => Zenv (W ω)) (Ee := E S.toZAction H) (ω := ω)
      hL hα hβ.le hq h1 h2 h3 x₀ (hT ζ x₀ hx₀ 1 one_pos)
      (hT ξ x₀ hx₀ 1 one_pos)
    have := hdd hζ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_of_le_left
      (lipMod_nonneg hL hα hβ.le _ _))] at this
    rw [Real.dist_eq]
    calc |ℓ ζ - ℓ ξ| ≤ max (lipMod L α β p.toReal ζ ξ) (lipMod L α β p.toReal ξ ζ) := hle
      _ = max (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ) := max_comm _ _
      _ < e := by linarith
  have hfc : Continuous f := by
    have : f = fun ξ => ENNReal.ofReal (ℓ ξ) := funext hfℓ
    rw [this]; exact ENNReal.continuous_ofReal.comp hℓc
  have hF : ∀ v : W1p N m p O,
      ∫⁻ x in O, HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x
        (v.grad x) = ∫⁻ x in O, f (v.grad x) :=
    fun v => setLIntegral_congr_fun hOo.measurableSet fun x hx => hAω.2 _ x hx x₀ hx₀
  refine hQC O hOo hOb ⟨x₀, hx₀⟩ f hfc ⟨β, fun ξ => HupperLim_le_growth (fun ε y ξ => h2 _ ξ) x₀ ξ⟩
    fun v vs hconv => ?_
  have := gammaLimit_lsc (fun _ => sdiff_subset) hAω.1 v vs hconv
  simpa only [hF] using this

end StochHomog
