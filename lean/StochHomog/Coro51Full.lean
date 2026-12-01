import StochHomog.FinalWhom

/-!
# Corollary 5.1 in full: continuity of `W_hom(ω,·)` and the ergodic case

`coro_5_1` gives the Γ-convergence and the formula for `W_hom`. The conclusions of Theorem 3.19
also include the continuity of `W_hom(ω,·)` and, in the ergodic case, `W_hom(ω,ξ) = W_hom(ξ)` for
a.e. `ω` and every `ξ`; `coro_5_1_whom` states them for `W = W̃ + a h(det ·)`, with the same
hypotheses as `coro_5_1`.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Corollary 5.1**, the remaining conclusions of Theorem 3.19: for a.e. `ω`, `W_hom(ω,·)` is
continuous; if the dynamical system is ergodic, `W_hom(ω,ξ) = W_hom(ξ)` for a.e. `ω` and every
`ξ`. -/
theorem coro_5_1_whom [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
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
    (∀ᵐ ω ∂P, ∀ x ∈ O, Continuous (fun ξ =>
      HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε)) (Oeps O S.toZAction H ω) x ξ)) ∧
    (S.IsErgodic → ∀ᵐ ω ∂P, ∀ ξ, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε)) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (WhomErg (P := P) p S H (fun ω => Zenv (detIntegrand Wt a h ω)) ξ)) := by
  have ham : ∀ ω, Measurable (a ω) := fun ω => haj.comp (measurable_const.prodMk measurable_id)
  obtain ⟨β, hβ, hI0, hI1, hIZ2, -⟩ := detIntegrand_hyps_paper (P := P) S a ham hE1 hη hθ
    hE2 hE3 h hE4 hhfin Wt (measurable_uncurry_of_randomIntegrand hWtj) hE7 hν hE8 hE9
  have hWj : Measurable fun q : Ω × Sp N × Mat N N => detIntegrand Wt a h q.1 q.2.1 q.2.2 :=
    hWtj.add ((ENNReal.measurable_ofReal.comp (haj.comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))).mul
      (hE4.1.comp (measurable_mdet.comp (measurable_snd.comp measurable_snd))))
  exact ⟨WhomSing_continuous_complete hp hOo hOb S hHY hH1 (detIntegrand Wt a h) hWj hμ hβ hI0 hI1
    hIZ2, fun hErg => WhomSing_ergodic_complete hp hOo hOb S hErg hHY hH1 (detIntegrand Wt a h) hWj
    hμ hβ hI0 hI1 hIZ2⟩

end StochHomog
