import StochHomog.Assembly
import StochHomog.PoincareCell
import StochHomog.Prop211
import StochHomog.ZjMeasurable

/-!
# The main theorems, with Rellich–Kondrachov and Poincaré–Wirtinger proved

The theorems of `Assembly.lean` with the two remaining cited results supplied:

* `citedRellich` (`RellichDomain.lean`): `CitedRellich p O` for `1 < p < ∞` and `O` a bounded
  open set with Lipschitz boundary;
* `poincareWirtinger_cell` (`PoincareCell.lean`): the Poincaré–Wirtinger inequality on the
  connected cells `]0,1[ᴺ ∖ H̄` (`PWCell`).

The hypotheses are those of the article: `1 < p < ∞` (line 271: "let `p > 1`"), `O` bounded
open with Lipschitz boundary, `W` a random integrand (`hWj`, footnote of §1). In the singular
case (Theorem 3.19, Corollary 5.1), the measurability of `𝒵W` used without proof by the article
(`\todo{justifier que 𝒵W_ε est un random integrand}`) is proved (`ZjMeasurable.lean`): the
sections `(ω,x) ↦ 𝒵W(ω,x,ξ)` are a.e.-measurable for `P ⊗ 𝓛ᴺ` (measurable projection:
analytic sets are null-measurable) and `𝒵W(ω,x,·)` is continuous, which suffices. The variants
with `hSm` (measurability of the subadditive process) are kept as well.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

theorem gammaConverges_complete [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (Function.uncurry (W ε)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hC5 : ∀ x ∈ O, ∀ ξ, HupperLim p W Oe x ξ ≤ HlowerLim p W Oe x ξ) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p W Oe x (u.grad x)) :=
  gammaConverges_of_measurable hp hOo hOb hOeo hsub hC1 hC2 (citedRellich hp1 hp hOo hOb hLipO) citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) W hWm hα hβ hC3 hC4 hC5

/-- **The second Γ-convergence theorem** (`Second-Main-Gamma-CVG-Theorem`). -/
theorem secondGammaConverges_complete [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (Function.uncurry (W ε)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hCZ4 : ∀ ε x ξ, Zenv (W ε) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hCZ5 : ∀ x ∈ O, ∀ ξ, HupperLim p (fun ε => Zenv (W ε)) Oe x ξ ≤
      HlowerLim p (fun ε => Zenv (W ε)) Oe x ξ)
    (hC6 : ∀ ε, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ε) lam) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p (fun ε => Zenv (W ε)) Oe x (u.grad x)) := by
  have hZm : ∀ ε, MeasurableEnough (Zenv (W ε)) := fun ε =>
    measurableEnough_Zenv_analytic Fact.out hp (hWm ε) hβ.le (hCZ4 ε)
  exact secondGammaConverges hp hOo hOb hOeo hsub hC1 hC2 (citedRellich hp1 hp hOo hOb hLipO) citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) (citedSingularRelaxation hp) W hWm hZm hα hβ hC3
    hCZ4 hCZ5 hC6

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorem 3.16** (stochastic homogenization, `p`-growth case). -/
theorem stochasticHomogenization_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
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
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O =>
          ∫⁻ x in O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H W ξ ω) :=
  stochasticHomogenization (citedSubadditiveErgodic N) hp
    (citedCellExtension_of_poincareWirtinger hp (poincareWirtinger_cell hp)) (citedBiLipComposition hp) hOo hOb (citedRellich hp1 hp hOo hOb hLipO)
    citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ
    hL hI0 hI1 hI2 hI3 hSm

/-- **Theorem 3.19** (stochastic homogenization, singular case). -/
theorem stochasticHomogenizationSingular_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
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
      AEMeasurable (Sxi p (fun ω => Zenv (W ω)) (E S.toZAction H) ξ A) P) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O => ∫⁻ x in O,
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O,
        HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (W ω)) ξ ω) := by
  have hZm : ∀ᵐ ω ∂P, ∀ ε, MeasurableEnough (Zenv (Wscaled W ω ε)) := by
    filter_upwards [hIZ2] with ω h2 ε
    exact measurableEnough_Zenv_analytic Fact.out hp
      ((hWm ω).comp ((measurable_fst.const_smul ε⁻¹).prodMk measurable_snd)) hβ.le
      (fun x ξ => h2 _ ξ)
  exact stochasticHomogenizationSingular (citedSubadditiveErgodic N) hp
    (citedCellExtension_of_poincareWirtinger hp (poincareWirtinger_cell hp)) (citedBiLipComposition hp)
    (citedSingularRelaxation hp) (citedZLipschitz Fact.out hp) hOo hOb (citedRellich hp1 hp hOo hOb hLipO) citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ hI0 hI1 hIZ2 hI4 hSm hZm

/-- **Theorem 3.16** when `W` is a random integrand (no `hSm`). -/
theorem stochasticHomogenization_of_randomIntegrand_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O =>
          ∫⁻ x in O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H W ξ ω) :=
  stochasticHomogenization_of_randomIntegrand (citedSubadditiveErgodic N) hp
    (citedCellExtension_of_poincareWirtinger hp (poincareWirtinger_cell hp)) (citedBiLipComposition hp) hOo hOb (citedRellich hp1 hp hOo hOb hLipO) S hHY
    hH0 hH1 W hWj hα hβ hL hI0 hI1 hI2 hI3

/-- **Theorem 3.19** (`Stochastic-Homog-Theorem`) for a random integrand `W`: no hypothesis on
`𝒵W` beyond (𝒵I₂) (the measurability of `𝒵W` is proved, `Sxi_Zenv_aemeasurable_of_randomIntegrand`). -/
theorem stochasticHomogenizationSingular_of_randomIntegrand_complete [NeZero N]
    [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI4 : ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ω) lam) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O => ∫⁻ x in O,
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O,
        HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (W ω)) ξ ω) :=
  stochasticHomogenizationSingular_final hp (poincareWirtinger_cell hp) hOo hOb
    (citedRellich hp1 hp hOo hOb hLipO) S hHY hH0 hH1 W (measurable_uncurry_of_randomIntegrand hWj)
    hα hβ hI0 hI1 hIZ2 hI4 (Sxi_Zenv_aemeasurable_of_randomIntegrand hp S hH1 W hWj hβ.le hIZ2)

/-- **Corollary 5.1** (`Coro-Stoch-Homog-Det`), for `W̃` and `a` random integrands (so that
`W = W̃ + a h(det ·)` is a random integrand, as Theorem 3.19 requires). -/
theorem coroStochasticHomogDet_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (a : Ω → Sp N → ℝ) (haj : Measurable fun q : Ω × Sp N => a q.1 q.2)
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞)
    (hWtj : Measurable fun q : Ω × Sp N × Mat N N => Wt q.1 q.2.1 q.2.2)
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω)) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled (detIntegrand Wt a h) ω)
          (Oeps O S.toZAction H ω))
        (fun u : W1p N N p O => ∫⁻ x in O,
          HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O,
        HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) x ξ =
          HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
          (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (detIntegrand Wt a h ω)) ξ ω) := by
  have ham : ∀ ω, Measurable (a ω) := fun ω => haj.comp (measurable_const.prodMk measurable_id)
  obtain ⟨β, hβ, hI0, hI1, hIZ2, hI4⟩ := detIntegrand_hyps (P := P) S a ham hE1 hη hθ
    hE2 hE3 h hE4 Wt (measurable_uncurry_of_randomIntegrand hWtj) hE7 hν hE8 hE9
  have hWj : Measurable fun q : Ω × Sp N × Mat N N => detIntegrand Wt a h q.1 q.2.1 q.2.2 :=
    hWtj.add ((ENNReal.measurable_ofReal.comp (haj.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))).mul
      (hE4.1.comp (measurable_mdet.comp (measurable_snd.comp measurable_snd))))
  exact stochasticHomogenizationSingular_of_randomIntegrand_complete hp hp1 hOo hOb hLipO S hHY
    hH0 hH1 (detIntegrand Wt a h) hWj hμ hβ hI0 hI1 hIZ2 hI4

/-- **Corollary 5.1 exactly as in the article**: (E₄) includes `h < ∞` on `ℝ ∖ {0}`, and the
finiteness of `𝒵W` comes from Lemma A.13 (`lemma_A13`), as in the article's proof.
`coroStochasticHomogDet_complete` above is the more general version, without `hhfin`.
As there, for `W̃` and `a` random integrands (so that
`W = W̃ + a h(det ·)` is a random integrand, as Theorem 3.19 requires). -/
theorem coro_5_1 [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLipO : HasLipschitzBoundary O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (a : Ω → Sp N → ℝ) (haj : Measurable fun q : Ω × Sp N => a q.1 q.2)
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ) (hhfin : ∀ s, s ≠ 0 → h s ≠ ⊤)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞)
    (hWtj : Measurable fun q : Ω × Sp N × Mat N N => Wt q.1 q.2.1 q.2.2)
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω)) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled (detIntegrand Wt a h) ω)
          (Oeps O S.toZAction H ω))
        (fun u : W1p N N p O => ∫⁻ x in O,
          HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O,
        HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) x ξ =
          HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
            (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
          (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (detIntegrand Wt a h ω)) ξ ω) := by
  have ham : ∀ ω, Measurable (a ω) := fun ω => haj.comp (measurable_const.prodMk measurable_id)
  obtain ⟨β, hβ, hI0, hI1, hIZ2, hI4⟩ := detIntegrand_hyps_paper (P := P) S a ham hE1 hη hθ
    hE2 hE3 h hE4 hhfin Wt (measurable_uncurry_of_randomIntegrand hWtj) hE7 hν hE8 hE9
  have hWj : Measurable fun q : Ω × Sp N × Mat N N => detIntegrand Wt a h q.1 q.2.1 q.2.2 :=
    hWtj.add ((ENNReal.measurable_ofReal.comp (haj.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))).mul
      (hE4.1.comp (measurable_mdet.comp (measurable_snd.comp measurable_snd))))
  exact stochasticHomogenizationSingular_of_randomIntegrand_complete hp hp1 hOo hOb hLipO S hHY
    hH0 hH1 (detIntegrand Wt a h) hWj hμ hβ hI0 hI1 hIZ2 hI4

/-- **Proposition 2.11** (`Prop-Gamma-Cvg-Cvg-infimum`), with Rellich–Kondrachov and
Poincaré–Wirtinger proved: `O` bounded connected open with Lipschitz boundary, `1 < p < ∞`. -/
theorem tendsto_thetaE_complete [NeZero N] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p]
    (hp : p ≠ ⊤) (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hOc : IsConnected O) (hLipO : HasLipschitzBoundary O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hD : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ ε u, ENNReal.ofReal K * ∫⁻ x in Oe ε, ‖(u : W1p N m p (Oe ε)).grad x‖ₑ ^ p.toReal ≤
      I ε u)
    (hIgrad : ∀ ε (u v : W1p N m p (Oe ε)), u.grad =ᵐ[volume.restrict (Oe ε)] v.grad →
      I ε u = I ε v)
    (hΓ : GammaConvergesOe I Ilim) {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O))
    (κ : Tgt m) :
    Tendsto (thetaE I f κ) (𝓝[>] 0) (𝓝 (theta Ilim ϱ f κ)) := by
  obtain ⟨C₁, hPW⟩ := citedPoincareWirtinger (m := m) hp hOo hOb hOc hLipO
  exact tendsto_thetaE hp hp1 hOb (hOo.measure_ne_zero volume hOc.nonempty) hOeo hsub hD hC2 hPW
    (citedRellich hp1 hp hOo hOb hLipO) I Ilim hK hcoer hIgrad hΓ hf κ

end StochHomog
