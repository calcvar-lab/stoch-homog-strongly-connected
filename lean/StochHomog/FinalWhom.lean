import StochHomog.Final
import StochHomog.WhomContinuous
import StochHomog.CitedLscQc

/-!
# Theorems 3.16 and 3.19: continuity of `W_hom(ω,·)` and the ergodic case, complete versions

With the hypotheses of the paper only (those of `stochasticHomogenization_of_randomIntegrand_complete`
and `stochasticHomogenizationSingular_of_randomIntegrand_complete`):

* `Whom_continuous_complete`, `WhomSing_continuous_complete`: for a.e. `ω` and every `x ∈ O`,
  `ξ ↦ W_lim(ω,x,ξ)` is continuous (first property of `W_hom` in Theorems 3.16 and 3.19);
* `Whom_ergodic_complete`, `WhomSing_ergodic_complete`: if the dynamical system is ergodic, for
  a.e. `ω`, every `ξ` and every `x ∈ O`, `W_lim(ω,x,ξ) = W_hom(ξ)` (last assertion of
  Theorems 3.16 and 3.19).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorem 3.16**, first property of `W_hom`: `W_hom(ω,·)` is continuous. -/
theorem Whom_continuous_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) :
    ∀ᵐ ω ∂P, ∀ x ∈ O,
      Continuous (fun ξ => HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ) :=
  homog_limit_continuous (citedSubadditiveErgodic N) hp hOo hOb S hHY W hα hβ hL hI0 hI1 hI2 hI3
    (Sxi_aemeasurable_of_randomIntegrand hp S hH1 W hWj hL hI3)

/-- **Theorem 3.16, ergodic case**: for a.e. `ω` and **every** `ξ`, `W_hom(ω,ξ) = W_hom(ξ)`. -/
theorem Whom_ergodic_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) (hErg : S.IsErgodic) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) :
    ∀ᵐ ω ∂P, ∀ ξ, ∀ x ∈ O,
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (WhomErg (P := P) p S H W ξ) :=
  homog_limit_ergodic (citedSubadditiveErgodic N) hp hOo hOb S hErg hHY W hα hβ hL hI0 hI1 hI2
    hI3 (Sxi_aemeasurable_of_randomIntegrand hp S hH1 W hWj hL hI3)

/-- The hypotheses (I₀)–(I₃) for `𝒵W` (Steps 1–2 of the proof of Theorem 3.19). -/
theorem Zenv_hyps [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (S : DynSystem P N)
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β : ℝ} (hβ : 0 ≤ β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ᵐ ω ∂P, ∀ z x ξ, Zenv (W ω) (x + zcast z) ξ = Zenv (W (S.T z ω)) x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv (W ω) x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (W ω) x ξ ≤ Zenv (W ω) x ζ +
        ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) := by
  obtain ⟨L, hL, hLip⟩ := citedZLipschitz (N := N) (m := m) Fact.out hp β hβ
  exact ⟨L, hL, hI0.mono fun ω h => Zenv_stationary S h, hI1.mono fun ω h => le_Zenv hp h,
    hIZ2.mono fun ω h => hLip (W ω) (measurable_uncurry_of_randomIntegrand hWj ω) h⟩

/-- **Theorem 3.19**, first property of `W_hom`: `W_hom(ω,·)` is continuous. -/
theorem WhomSing_continuous_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) :
    ∀ᵐ ω ∂P, ∀ x ∈ O, Continuous (fun ξ =>
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ) := by
  obtain ⟨L, hL, hZ0, hZ1, hZ3⟩ := Zenv_hyps hp S W hWj hβ.le hI0 hI1 hIZ2
  exact homog_limit_continuous (citedSubadditiveErgodic N) hp hOo hOb S hHY
    (fun ω => Zenv (W ω)) hα hβ.le hL hZ0 hZ1 hIZ2 hZ3
    (Sxi_Zenv_aemeasurable_of_randomIntegrand hp S hH1 W hWj hβ.le hIZ2)

/-- **Theorem 3.19, ergodic case**: for a.e. `ω` and **every** `ξ`, `W_hom(ω,ξ) = W_hom(ξ)`. -/
theorem WhomSing_ergodic_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) (hErg : S.IsErgodic) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) :
    ∀ᵐ ω ∂P, ∀ ξ, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (WhomErg (P := P) p S H (fun ω => Zenv (W ω)) ξ) := by
  obtain ⟨L, hL, hZ0, hZ1, hZ3⟩ := Zenv_hyps hp S W hWj hβ.le hI0 hI1 hIZ2
  exact homog_limit_ergodic (citedSubadditiveErgodic N) hp hOo hOb S hErg hHY
    (fun ω => Zenv (W ω)) hα hβ.le hL hZ0 hZ1 hIZ2 hZ3
    (Sxi_Zenv_aemeasurable_of_randomIntegrand hp S hH1 W hWj hβ.le hIZ2)

end StochHomog

namespace StochHomog

open Homogenization

universe v

variable {N m : ℕ} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition 3.17** with the hypotheses of the paper: for a.e. `ω`, (a) there is `c(ω) > 0`
with `c(ω)|ξ|ᵖ ≤ W_hom(ω,ξ) ≤ β(1+|ξ|ᵖ)` for every `ξ`, and (b) `W_hom(ω,·)` is quasiconvex. -/
theorem prop317_complete [NeZero N] [IsProbabilityMeasure P]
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
    (∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O,
      ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ ∧
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) ∧
    ∀ᵐ ω ∂P, ∀ x ∈ O,
      Quasiconvex (fun ξ => HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ) := by
  have hCE := citedCellExtension_of_poincareWirtinger (N := N) (m := m) hp (poincareWirtinger_cell hp)
  have hR := citedRellich (m := m) hp1 hp hOo hOb hLipO
  have hWm := measurable_uncurry_of_randomIntegrand hWj
  have hSm := Sxi_aemeasurable_of_randomIntegrand hp S hH1 W hWj hL hI3
  exact ⟨prop316_bounds (citedSubadditiveErgodic N) hp hCE (citedBiLipComposition hp) hOo hOb hR
      citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ
      hL hI0 hI1 hI2 hI3 hSm,
    prop316_quasiconvex (citedSubadditiveErgodic N) hp hCE (citedBiLipComposition hp)
      (citedLscQuasiconvex p) hOo hOb hR citedMeasureLimit_holds
      (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ hL hI0 hI1 hI2 hI3 hSm⟩

/-- **Remark 3.20** with the hypotheses of the paper: the conclusions of Proposition 3.17 for the
`W_hom` of Theorem 3.19. -/
theorem remark320_complete [NeZero N] [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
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
    (∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O,
      ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤
        HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ ∧
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) ∧
    ∀ᵐ ω ∂P, ∀ x ∈ O, Quasiconvex (fun ξ =>
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ) := by
  have hCE := citedCellExtension_of_poincareWirtinger (N := N) (m := m) hp (poincareWirtinger_cell hp)
  have hR := citedRellich (m := m) hp1 hp hOo hOb hLipO
  have hWm := measurable_uncurry_of_randomIntegrand hWj
  have hSm := Sxi_Zenv_aemeasurable_of_randomIntegrand hp S hH1 W hWj hβ.le hIZ2
  have hZm : ∀ᵐ ω ∂P, ∀ ε, MeasurableEnough (Zenv (Wscaled W ω ε)) := by
    filter_upwards [hIZ2] with ω h2 ε
    exact measurableEnough_Zenv_analytic Fact.out hp
      ((hWm ω).comp ((measurable_fst.const_smul ε⁻¹).prodMk measurable_snd)) hβ.le
      (fun x ξ => h2 _ ξ)
  exact ⟨remark318_bounds (citedSubadditiveErgodic N) hp hCE (citedBiLipComposition hp)
      (citedSingularRelaxation hp) (citedZLipschitz Fact.out hp) hOo hOb hR citedMeasureLimit_holds
      (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ hI0 hI1 hIZ2 hI4 hSm hZm,
    remark318_quasiconvex (citedSubadditiveErgodic N) hp hCE (citedBiLipComposition hp)
      (citedSingularRelaxation hp) (citedZLipschitz Fact.out hp) (citedLscQuasiconvex p) hOo hOb hR
      citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ
      hI0 hI1 hIZ2 hI4 hSm hZm⟩

end StochHomog
