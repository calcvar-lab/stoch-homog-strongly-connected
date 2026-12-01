import StochHomog.Quasiconvex
import StochHomog.Relaxation

/-!
# The second `Γ(Lᵖ(O_ε,O))`-convergence theorem (`p`-ample integrands)

Formalization of Theorem `Second-Main-Gamma-CVG-Theorem`, for a fixed realization `ω` at which
(C₁)–(C₃), (𝒵C₄)–(𝒵C₅) and (C₆) hold:
`Γ(Lᵖ(O_ε,O))-lim_{ε→0} I_ε = ∫_O W_lim(x,∇u(x)) dx` with
`W_lim(x,ξ) = limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[𝒵W_ε;O_ε](x,ξ)`.

As in the paper, the proof combines:
* the relaxation theorem of singular integrals (Theorem A.6 `Appendix-Singular-relax-Theorem`,
  [OAH-NC-JPM-2017, Theorem 3.8]), a **cited result** (`CitedSingularRelaxation`):
  `Ī_ε(u) = ∫_{O_ε} 𝒵W_ε(x,∇u(x)) dx`;
* Theorem 3.3 applied to `𝒵W_ε` (coercivity from Remark A.7, `le_Zenv`);
* Proposition 2.13 (`gammaConvergesOe_relaxed_iff`).

The measurability of `𝒵W_ε` needed in Theorem 3.3 is that of Proposition A.14 and Corollary A.15(a);
it is an explicit hypothesis (`hZm`) here, discharged in `Assembly.lean` (`measurableEnough_Zenv_analytic`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

variable (N m) in
/-- **Cited result** (Theorem A.6 `Appendix-Singular-relax-Theorem`, [OAH-NC-JPM-2017, Theorem 3.8]):
for a bounded open `D` and a Borel `L` satisfying (R₁)–(R₃), the relaxed functional of
`u ↦ ∫_D L(x,∇u)` for the `Lᵖ(D)`-convergence is `u ↦ ∫_D 𝒵L(x,∇u)`. The relaxed functional is the
lower semicontinuous envelope `lscEnv` for the `Lᵖ(D)` (pseudo-)distance of `W^{1,p}(D;ℝᵐ)`, which
coincides with the sequential definition of the paper (metric topology). -/
def CitedSingularRelaxation (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ D : Set (Sp N), IsOpen D → Bornology.IsBounded D →
    ∀ L : Sp N → Mat m N → ℝ≥0∞, Measurable (Function.uncurry L) →
    ∀ α β : ℝ, 0 < α → 0 < β →
      (∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ L x ξ) →
      (∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) →
      (∃ lam, InClassLambda lam ∧ LambdaContinuity L lam) →
      ∀ u : W1p N m p D,
        lscEnv (fun v : W1p N m p D => ∫⁻ x in D, L x (v.grad x)) u =
          ∫⁻ x in D, Zenv L x (u.grad x)

/-- **The second `Γ`-convergence theorem** (`Second-Main-Gamma-CVG-Theorem`): under (C₁)–(C₃),
(𝒵C₄)–(𝒵C₅) and (C₆), `{I_ε}` `Γ(Lᵖ(O_ε,O))`-converges to
`u ↦ ∫_O limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[𝒵W_ε;O_ε](x,∇u(x)) dx`. -/
theorem secondGammaConverges [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O) (hRel : CitedSingularRelaxation N m p)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (Function.uncurry (W ε)))
    (hZm : ∀ ε, MeasurableEnough (Zenv (W ε)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hCZ4 : ∀ ε x ξ, Zenv (W ε) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hCZ5 : ∀ x ∈ O, ∀ ξ, HupperLim p (fun ε => Zenv (W ε)) Oe x ξ ≤
      HlowerLim p (fun ε => Zenv (W ε)) Oe x ξ)
    (hC6 : ∀ ε, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ε) lam) :
    GammaConvergesOe (intEnergy W Oe)
      (fun u : W1p N m p O => ∫⁻ x in O, HupperLim p (fun ε => Zenv (W ε)) Oe x (u.grad x)) := by
  -- the relaxed functionals: `Ī_ε(u) = ∫_{O_ε} 𝒵W_ε(x,∇u)` (Theorem A.6)
  have hrel : relaxed (p := p) (Ve := Oe) (intEnergy W Oe) = intEnergy (fun ε => Zenv (W ε)) Oe := by
    funext ε u
    exact hRel (Oe ε) (hOeo ε) (hOb.subset (hsub ε)) (W ε) (hWm ε) α β hα hβ (hC3 ε) (hCZ4 ε)
      (hC6 ε) u
  -- Theorem 3.3 for `𝒵W_ε`
  have h := gammaConverges hp hOo hOb hOeo hsub hC1 hC2 hR hML hZ (fun ε => Zenv (W ε)) hZm hα
    hβ.le (fun ε => le_Zenv hp (hC3 ε)) hCZ4 hCZ5
  -- Proposition 2.13
  rw [← hrel] at h
  exact (gammaConvergesOe_relaxed_iff hsub _ _).1 h

end StochHomog
