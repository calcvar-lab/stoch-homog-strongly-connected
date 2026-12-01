import StochHomog.Prop32

/-!
# Theorem 3.3: the `Γ(Lᵖ(O_ε,O))`-convergence

Formalization of Theorem `Main-Gamma-CVG-Theorem` (Theorem 3.3), for a fixed realization `ω` at
which (C₁)–(C₅) hold: `Γ(Lᵖ(O_ε,O))-lim_{ε→0} I_ε = ∫_O W_lim(x,∇u(x)) dx` with
`W_lim(x,ξ) = limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[W_ε;O_ε](x,ξ)` (`HupperLim`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- **Theorem 3.3** (`Main-Gamma-CVG-Theorem`): under (C₁)–(C₅), for all `u ∈ W^{1,p}(O;ℝᵐ)`,
`Γ-liminf I_ε(u) = Γ-limsup I_ε(u) = ∫_O W_lim(x,∇u(x)) dx`, i.e.
`{I_ε}` `Γ(Lᵖ(O_ε,O))`-converges to `u ↦ ∫_O W_lim(x,∇u(x)) dx`. -/
theorem gammaConverges [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, MeasurableEnough (W ε))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hC5 : ∀ x ∈ O, ∀ ξ, HupperLim p W Oe x ξ ≤ HlowerLim p W Oe x ξ) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p W Oe x (u.grad x)) := by
  intro u
  refine ⟨?_, gammaLimsup_le hp hOo hOb hOeo hsub hC2 hZ W hα hβ hC3 hC4 u⟩
  refine le_trans ?_ (gammaLiminf_ge hp hOo hOb hOeo hsub hC1 hC2 hR hML hZ W hWm hα hβ hC3 hC4 u)
  exact setLIntegral_mono_ae' hOo.measurableSet (Eventually.of_forall fun x hx => hC5 x hx _)

/-- The equalities of the proof of Theorem 3.3. -/
theorem gammaLiminf_eq_gammaLimsup [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, MeasurableEnough (W ε))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hC5 : ∀ x ∈ O, ∀ ξ, HupperLim p W Oe x ξ ≤ HlowerLim p W Oe x ξ) (u : W1p N m p O) :
    GammaLiminfOe (intEnergy W Oe) u = ∫⁻ x in O, HupperLim p W Oe x (u.grad x) ∧
      GammaLimsupOe (intEnergy W Oe) u = ∫⁻ x in O, HupperLim p W Oe x (u.grad x) := by
  have h := gammaConverges hp hOo hOb hOeo hsub hC1 hC2 hR hML hZ W hWm hα hβ hC3 hC4 hC5 u
  have hle := GammaLiminfOe_le_GammaLimsupOe (intEnergy W Oe) u
  exact ⟨le_antisymm (hle.trans h.2) h.1, le_antisymm h.2 (h.1.trans hle)⟩

/-- **Theorem 3.3** in the form of the paper: `W_ε(ω,·,·)` Borel (random integrand). -/
theorem gammaConverges_of_measurable [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (Function.uncurry (W ε)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hC5 : ∀ x ∈ O, ∀ ξ, HupperLim p W Oe x ξ ≤ HlowerLim p W Oe x ξ) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p W Oe x (u.grad x)) :=
  gammaConverges hp hOo hOb hOeo hsub hC1 hC2 hR hML hZ W
    (fun ε => measurableEnough_of_measurable (hWm ε)) hα hβ hC3 hC4 hC5

end StochHomog
