import StochHomog.ZenvMeasurable
import StochHomog.ZenvQc

/-!
# Measurability of `𝒵L` by the analytic-set argument (Proposition A.14, Corollary A.15(a))

A single argument gives the measurability of `𝒵W` needed in the paper:

* `aemeasurable_Zenv_section` (`ZenvMeasurable.lean`): for a random integrand `W` (jointly
  measurable in `(ω, x, ξ)`), the section `(ω, x) ↦ 𝒵W(ω, x, ξ)` is measurable for the
  completion of `𝓕 ⊗ 𝓑(ℝᴺ)` by `P ⊗ 𝓛ᴺ` (Cantor factorization, Polish parametrization of
  `W^{1,∞}_0(Y)`, projection of a Borel set, Lusin);
* `aemeasurable_comp_of_continuous` (Carathéodory): with the continuity of `𝒵W(ω, x, ·)`,
  this passes to `(ω, x) ↦ 𝒵W(ω, x, ξ + g(x))` for every Borel `g`;
* `measurableEnough_Zenv_analytic`: with `Ω` reduced to one point, `x ↦ 𝒵L(x, g(x))` is
  Lebesgue measurable for every Borel `g` (Corollary A.15(a)); this is the measurability used in
  the second Γ-convergence theorem (Theorem 3.8). It only uses the growth (𝒵C₄), not the
  `Λ`-continuity (C₆).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- **Carathéodory**: if every section `V(·, ζ)` is a.e.-measurable and `V(q, ·)` is continuous
for a.e. `q`, then `q ↦ V(q, G q)` is a.e.-measurable for every measurable `G`. -/
theorem aemeasurable_comp_of_continuous {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (V : X → Mat m N → ℝ≥0∞) (hsec : ∀ ζ, AEMeasurable (fun q => V q ζ) μ)
    (hcont : ∀ᵐ q ∂μ, Continuous (V q)) {G : X → Mat m N} (hG : Measurable G) :
    AEMeasurable (fun q => V q (G q)) μ := by
  set g := hG.stronglyMeasurable.approx
  have hgk : ∀ k, AEMeasurable (fun q => V q (g k q)) μ := by
    intro k
    have heq : (fun q => V q (g k q)) = fun q =>
        ∑ c ∈ (g k).range, ((g k) ⁻¹' {c}).indicator (fun q => V q c) q := by
      funext q
      rw [Finset.sum_eq_single (g k q)]
      · rw [indicator_of_mem (show q ∈ (g k) ⁻¹' {g k q} from rfl)]
      · intro c _ hc
        refine indicator_of_notMem (fun h => hc ?_) _
        have h' : g k q = c := h
        exact h'.symm
      · intro h; exact absurd ((g k).mem_range_self q) h
    rw [heq]
    exact Finset.aemeasurable_fun_sum _ fun c _ =>
      (hsec c).indicator ((g k).measurableSet_fiber c)
  refine aemeasurable_of_tendsto_metrizable_ae' hgk ?_
  filter_upwards [hcont] with q hq
  exact (hq.tendsto _).comp (hG.stronglyMeasurable.tendsto_approx q)

/-- **Proposition A.14 with `Ω` reduced to one point / Corollary A.15(a)** (analytic-set argument): if
`L` is Borel and `𝒵L ≤ β(1 + |ξ|ᵖ)`, then `x ↦ 𝒵L(x, g(x))` is Lebesgue measurable for every
Borel `g`. -/
theorem measurableEnough_Zenv_analytic [NeZero N] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {L : Sp N → Mat m N → ℝ≥0∞} (hLm : Measurable (uncurry L)) {β : ℝ} (hβ : 0 ≤ β)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) :
    MeasurableEnough (Zenv L) := by
  intro g hg
  -- the sections `x ↦ 𝒵L(x, ζ)`, from the random version with `Ω = Unit`
  have hsec : ∀ ζ, AEMeasurable (fun x => Zenv L x ζ) volume := by
    intro ζ
    have hWj : Measurable fun q : Unit × Sp N × Mat m N => L q.2.1 q.2.2 :=
      hLm.comp (measurable_snd.fst.prodMk measurable_snd.snd)
    have h := aemeasurable_Zenv_section (Measure.dirac ()) (fun _ => L) hWj ζ
    rw [Measure.dirac_prod] at h
    exact h.comp_measurable measurable_prodMk_left
  exact (aemeasurable_comp_of_continuous (Zenv L) hsec
    (Eventually.of_forall fun x => continuous_Zenv hp1 hp hLm hβ hR2 x) hg).nullMeasurable

end StochHomog
