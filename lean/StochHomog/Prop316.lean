import StochHomog.WhomLower

/-!
# Proposition 3.17 (a) and Remark 3.20: `c(ω)|ξ|ᵖ ≤ W_hom(ω,ξ) ≤ β(1+|ξ|ᵖ)`

Stated for the continuous version `W_lim(ω,x,ξ)` of `W_hom(ω,ξ)` given by Theorems 3.15 and 3.17
(`W_lim(ω,x,ξ) = W_hom(ω,ξ)` a.s. for each `ξ`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition 3.17 (a)** (`Prop-Properties-Whom`). -/
theorem prop316_bounds [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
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
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O,
      ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ ∧
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  obtain ⟨hA, -⟩ := stochasticHomogenization hAK hp hCE hBL hOo hOb hR hML hZ S hHY hH0 hH1 W
    hWm hα hβ hL hI0 hI1 hI2 hI3 hSm
  obtain ⟨hC1, -, hC2, -⟩ := lemma314 (m := m) hAK hp hCE hBL S hHY hH0 hH1 hOo hOb
  filter_upwards [hA, hI1, hI2, hC1, hC2] with ω hAω h1 h2 hd hext
  obtain ⟨c, hc, hlow⟩ := lower_bound_of_gammaConverges hp hOo hOb (fun _ => sdiff_subset) hd hext
    hR (Wscaled W ω) hα (fun ε x ξ => h1 _ ξ) _ hAω.1 hAω.2
  exact ⟨c, hc, fun ξ x hx => ⟨hlow ξ x hx, HupperLim_le_growth (fun ε y ξ => h2 _ ξ) x ξ⟩⟩

/-- **Remark 3.20** (`Remark-Properties-Whom-Sing`): the bounds of Proposition 3.17 (a) for the
`W_hom` of Theorem 3.19. -/
theorem remark318_bounds [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (hRel : CitedSingularRelaxation N m p) (hZL : CitedZLipschitz N m p)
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
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O,
      ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤
        HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ ∧
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  obtain ⟨hA, -⟩ := stochasticHomogenizationSingular hAK hp hCE hBL hRel hZL hOo hOb hR hML hZ
    S hHY hH0 hH1 W hWm hα hβ hI0 hI1 hIZ2 hI4 hSm hZm
  obtain ⟨hC1, -, hC2, -⟩ := lemma314 (m := m) hAK hp hCE hBL S hHY hH0 hH1 hOo hOb
  filter_upwards [hA, hI1, hIZ2, hC1, hC2] with ω hAω h1 h2 hd hext
  obtain ⟨c, hc, hlow⟩ := lower_bound_of_gammaConverges hp hOo hOb (fun _ => sdiff_subset) hd hext
    hR (Wscaled W ω) hα (fun ε x ξ => h1 _ ξ) _ hAω.1 hAω.2
  exact ⟨c, hc, fun ξ x hx => ⟨hlow ξ x hx, HupperLim_le_growth (fun ε y ξ => h2 _ ξ) x ξ⟩⟩

end StochHomog
