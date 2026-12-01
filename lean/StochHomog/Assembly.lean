import StochHomog.RelaxUpper
import StochHomog.SxiMeasurable
import StochHomog.DetFinite
import StochHomog.Extension
import StochHomog.SubadditiveErgodic
import StochHomog.BiLip
import StochHomog.ZenvMeasurableEnough

/-!
# Assembly: the main theorems with the proved cited results plugged in

The main theorems of the paper, with every cited result that has been **proved** in this
project supplied: `citedSubadditiveErgodic`, `citedBiLipComposition`, `citedMeasureLimit_holds`,
`citedLpDifferentiability`, `citedZLipschitz`, `citedSingularRelaxation`, and the extension
theorem `citedCellExtension_of_poincareWirtinger`. The provisional hypothesis `hZm` (Proposition A.14,
Corollary A.15(a)) is also discharged, by the analytic-set argument
(`measurableEnough_Zenv_analytic`): it only uses the growth (𝒵C₄).

What remains as hypotheses (to be proved next): `CitedRellich p O`, the Poincaré–Wirtinger
inequality on the cells `]0,1[ᴺ ∖ H̄` (`PWCell`), and the measurability hypotheses `hSm`
(resp. `hZj` in the variants where `𝒵W` is a random integrand).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

/-- The Poincaré–Wirtinger inequality on the cells `]0,1[ᴺ ∖ H̄` (hypothesis of the extension
theorem, still to be proved). -/
def PWCell (N m : ℕ) [NeZero N] (p : ℝ≥0∞) : Prop :=
  ∀ H : Set (Sp N), IsOpen H → H ⊆ cubeK 1 → HasLipschitzBoundary H →
    Disjoint (closure H) (frontier (cubeK (N := N) 1)) → IsConnected (cubeK 1 \ closure H) →
      ∃ C₁ : ℝ≥0, CitedPoincareWirtinger (m := m) p (cubeK 1 \ closure H) C₁

/-- **Theorem 3.3** (`Gamma-Cvg-Theorem`). -/
theorem gammaConverges_final [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (Function.uncurry (W ε)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hC5 : ∀ x ∈ O, ∀ ξ, HupperLim p W Oe x ξ ≤ HlowerLim p W Oe x ξ) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p W Oe x (u.grad x)) :=
  gammaConverges_of_measurable hp hOo hOb hOeo hsub hC1 hC2 hR citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) W hWm hα hβ hC3 hC4 hC5

/-- **The second Γ-convergence theorem** (`Second-Main-Gamma-CVG-Theorem`). -/
theorem secondGammaConverges_final [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O)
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
  exact secondGammaConverges hp hOo hOb hOeo hsub hC1 hC2 hR citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) (citedSingularRelaxation hp) W hWm hZm hα hβ hC3
    hCZ4 hCZ5 hC6

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorem 3.16** (stochastic homogenization, `p`-growth case). -/
theorem stochasticHomogenization_final [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hPWc : PWCell N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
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
    (citedCellExtension_of_poincareWirtinger hp hPWc) (citedBiLipComposition hp) hOo hOb hR
    citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ
    hL hI0 hI1 hI2 hI3 hSm

/-- **Theorem 3.19** (stochastic homogenization, singular case). -/
theorem stochasticHomogenizationSingular_final [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hPWc : PWCell N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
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
    (citedCellExtension_of_poincareWirtinger hp hPWc) (citedBiLipComposition hp)
    (citedSingularRelaxation hp) (citedZLipschitz Fact.out hp) hOo hOb hR citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ hI0 hI1 hIZ2 hI4 hSm hZm

/-- **Theorem 3.16** when `W` is a random integrand (no `hSm`). -/
theorem stochasticHomogenization_of_randomIntegrand_final [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hPWc : PWCell N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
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
    (citedCellExtension_of_poincareWirtinger hp hPWc) (citedBiLipComposition hp) hOo hOb hR S hHY
    hH0 hH1 W hWj hα hβ hL hI0 hI1 hI2 hI3

/-- **Theorem 3.19** when `𝒵W` is a random integrand (no `hSm`; hypothesis `hZj`). -/
theorem stochasticHomogenizationSingular_of_randomIntegrand_final [NeZero N]
    [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hPWc : PWCell N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    (hZj : Measurable fun q : Ω × Sp N × Mat m N => Zenv (W q.1) q.2.1 q.2.2)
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
  stochasticHomogenizationSingular_of_randomIntegrand (citedSubadditiveErgodic N) hp
    (citedCellExtension_of_poincareWirtinger hp hPWc) (citedBiLipComposition hp)
    (citedSingularRelaxation hp) hOo hOb hR S hHY hH0 hH1 W hWm hZj hα hβ hI0 hI1 hIZ2 hI4

/-- **Corollary 5.1** (`Coro-Stoch-Homog-Det`). -/
theorem coroStochasticHomogDet_final [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hPWc : PWCell N N p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := N) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (a : Ω → Sp N → ℝ) (ham : ∀ ω, Measurable (a ω))
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞) (hWtm : ∀ ω, Measurable (uncurry (Wt ω)))
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω))
    (hZj : Measurable fun q : Ω × Sp N × Mat N N => Zenv (detIntegrand Wt a h q.1) q.2.1 q.2.2) :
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
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (detIntegrand Wt a h ω)) ξ ω) :=
  coroStochasticHomogDet (citedSubadditiveErgodic N) hp
    (citedCellExtension_of_poincareWirtinger hp hPWc) (citedBiLipComposition hp)
    (citedSingularRelaxation hp) hOo hOb hR S hHY hH0 hH1 a ham hE1 hη hθ hE2 hE3 h hE4 Wt hWtm
    hE7 hμ hν hE8 hE9 hZj

end StochHomog
