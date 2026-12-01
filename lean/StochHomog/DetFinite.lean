import StochHomog.CitedBenBelgacem
import StochHomog.CitedFonseca
import Homogenization.ZaffFinite
import Homogenization.MeasureLimit
import StochHomog.CitedZLipschitz
import StochHomog.LpDiff
import StochHomog.SxiMeasurable

/-!
# Corollary 5.1 (`Coro-Stochastic-Homog-Theorem`)

In the proof of Corollary 5.1 of the article, the Dacorogna–Ribeiro lemma is only used to show
that `𝒵W(ω,x,·)` is finite. This file gives another proof of this finiteness, by piecewise affine pyramids
(library `Homogenization.ZaffFinite`): if `L < ∞` on `{|det| ≥ γ}`, then `𝒵_aff L < ∞` everywhere
(`Zaff_ne_top_of_det`), and `𝒵L ≤ 𝒵_aff L` (`ZU_le_Zaff`).

* for `ζ` invertible and `e ≠ 0`, the sectors of the pyramid with `a = ζ(λe)` have gradients
  `ζ + a ⊗ g_σ = ζ ∘ (I + λ e ⊗ g_σ)`, of determinant `det ζ (1 + λ g_σ(e))` (matrix determinant
  lemma); with `g_σ(e) ≠ 0` (library `exists_polyWeights`) and `λ` large, these determinants are
  `≥ γ` in absolute value, so `𝒵_aff L(ζ) < ∞` (library `Zaff_ne_top_of_pyramid`);
* the rank induction of the library (`lemmaree`, applied to `𝒵_aff L`) and `𝒵_aff 𝒵_aff = 𝒵_aff`
  extend the finiteness to all matrices.

Then (𝒵I₂) follows as in the article (`Zenv_detIntegrand_le`: Fonseca (b), `𝒵W ≤ 𝓡W`, Ben
Belgacem), the hypotheses of Theorem 3.19 are verified (`detIntegrand_hyps`) and
**Corollary 5.1** is `coroStochasticHomogDet`; the `p`-growth of `W_lim` (Remark 5.2) is
`coroDet_growth`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N : ℕ}

theorem apply_eq_sum_ent (A : Mat N N) (v : Sp N) (i : Fin N) :
    A v i = ∑ j, ent A i j * v j := by
  have hv : A v = ∑ j, v j • A (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [hv, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ent, matCoordEquiv_apply, mul_comm]

/-- Determinant of a rank-one perturbation: `det(ζ + ζ(u) ⊗ g) = det ζ (1 + g(u))`. -/
theorem mdet_add_smulRight (ζ : Mat N N) (g : Sp N →L[ℝ] ℝ) (u : Sp N) :
    mdet (ζ + g.smulRight (ζ u)) = mdet ζ * (1 + g u) := by
  classical
  set A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => ent ζ i j
  set v : Fin N → ℝ := fun j => g (Pi.single j 1)
  have hent : (Matrix.of fun i j => ent (ζ + g.smulRight (ζ u)) i j) =
      A * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [Matrix.of_apply, ent_add, A, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
    congr 1
    rw [← Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply, v]
    rw [← apply_eq_sum_ent]
    simp [ent, matCoordEquiv_apply, mul_comm]
  rw [mdet_eq_det_ent, hent, Matrix.det_mul, ← mdet_eq_det_ent,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 2
  rw [dotProduct]
  conv_rhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [v]
  rw [show (Pi.single j (u j) : Sp N) = u j • Pi.single j 1 by
    ext k; by_cases hk : k = j
    · subst hk; simp
    · simp [hk], map_smul, smul_eq_mul, mul_comm]

/-- If `L < ∞` on `{|det| ≥ γ}`, then `𝒵_aff L < ∞` everywhere. -/
theorem Zaff_ne_top_of_det [NeZero N] (L : Mat N N → ℝ≥0∞) {γ : ℝ}
    (hL : ∀ ξ, γ ≤ |mdet ξ| → L ξ ≠ ⊤) (ξ : Mat N N) : Zaff L ξ ≠ ⊤ := by
  -- invertible matrices
  have hinv : ∀ ζ : Mat N N, mdet ζ ≠ 0 → Zaff L ζ ≠ ⊤ := by
    intro ζ hζ
    set e : Sp N := Pi.single 0 1
    have he : e ≠ 0 := by intro h; have := congrFun h 0; simp [e] at this
    obtain ⟨w, hw, hwe⟩ := exists_polyWeights he
    obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image Finset.univ
      (fun σ : Fin N → Bool => |polyGrad w σ e|) ⟨fun _ => true, Finset.mem_univ _⟩
    set ε₀ := |polyGrad w σ₀ e|
    have hε₀ : 0 < ε₀ := abs_pos.2 (hwe σ₀)
    have hd : 0 < |mdet ζ| := abs_pos.2 hζ
    set lam := (|γ| / |mdet ζ| + 1) / ε₀
    refine Zaff_ne_top_of_pyramid L hw (ζ (lam • e)) ζ fun σ =>
      ne_top_of_le_ne_top (hL _ ?_) (Zaff_le L _)
    rw [mdet_add_smulRight, abs_mul]
    have hg : ε₀ ≤ |polyGrad w σ e| := hσ₀ σ (Finset.mem_univ _)
    have hlam : 0 ≤ lam := by positivity
    have h1 : |γ| / |mdet ζ| ≤ |1 + polyGrad w σ (lam • e)| := by
      rw [map_smul, smul_eq_mul]
      have : lam * ε₀ = |γ| / |mdet ζ| + 1 := by simp only [lam]; field_simp
      have h2 : lam * ε₀ ≤ |lam * polyGrad w σ e| := by
        rw [abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left hg hlam
      have h3 := abs_sub_abs_le_abs_sub (lam * polyGrad w σ e) (-1)
      rw [sub_neg_eq_add, abs_neg, abs_one, add_comm] at h3
      linarith
    calc γ ≤ |γ| := le_abs_self γ
      _ = |mdet ζ| * (|γ| / |mdet ζ|) := by field_simp
      _ ≤ |mdet ζ| * |1 + polyGrad w σ (lam • e)| := by gcongr
  -- all matrices, by the rank induction of the library
  have h := lemmaree le_rfl (Zaff L) (fun ζ hker => by
    refine hinv ζ ?_
    have hu : IsUnit (ζ : Sp N →ₗ[ℝ] Sp N) := (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
    rw [mdet, ContinuousLinearMap.det]
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero) ξ
  rwa [Zaff_Zaff] at h

variable {m : ℕ} in
/-- `𝒵L ≤ 𝒵_aff L` (`Aff₀ ⊆ W^{1,∞}_0`). -/
theorem ZU_le_Zaff (L : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ZU L (cube 1 0) ξ ≤ Zaff L ξ :=
  le_iInf₂ fun φ hφ => iInf₂_le φ ⟨hφ.1, hφ.2.1⟩

/-- **Lemma A.13** of the article (`Lemma-Finiteness-ZL-det`, case `d = m = N` of
[AHHLM26, Lemma 13]): if `L(ζ) < ∞` for every `ζ` with `det ζ ≠ 0`, then `𝒵̂L = 𝒵_aff L` and
`𝒵L` are finite everywhere. (`Zaff_ne_top_of_det` is the stronger statement where finiteness
on `{|det| ≥ γ}` suffices.) -/
theorem lemma_A13 [NeZero N] (L : Mat N N → ℝ≥0∞) (hL : ∀ ζ, mdet ζ ≠ 0 → L ζ ≠ ⊤)
    (ξ : Mat N N) : Zaff L ξ ≠ ⊤ ∧ ZU L (cube 1 0) ξ ≠ ⊤ := by
  have h := Zaff_ne_top_of_det L (γ := 1) (fun ζ hd => hL ζ (fun h0 => by
    rw [h0, abs_zero] at hd; linarith)) ξ
  exact ⟨h, ne_top_of_le_ne_top h (ZU_le_Zaff L ξ)⟩

/-! ### Corollary 5.1 -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
/-- (𝒵I₂) for `W` of §5 (proof of Corollary 5.1), the finiteness of `𝒵W` being obtained from
`Zaff_ne_top_of_det` instead of the Dacorogna–Ribeiro lemma. -/
theorem Zenv_detIntegrand_le [NeZero N] {p : ℝ≥0∞}
    {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ} {h : ℝ → ℝ≥0∞} {γ τ θ ν : ℝ}
    (hE4 : HypE4 h γ τ) (hθ : 0 < θ) (hν : 0 < ν) :
    ∃ β : ℝ, 0 < β ∧ ∀ ω, Measurable (uncurry (detIntegrand Wt a h ω)) → (∀ x, a ω x ≤ θ) →
      (∀ x ξ, Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal)) →
      ∀ x ξ, Zenv (detIntegrand Wt a h ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  set δ := max (ν + τ * θ) 1
  have hδ : 0 < δ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨β, hβ, hB⟩ := citedBenBelgacem (N := N) p γ δ hE4.2.1 hδ
  refine ⟨β, hβ, fun ω hWm ha hWt x => ?_⟩
  set L := detIntegrand Wt a h ω
  have hdet : ∀ ξ, γ ≤ |mdet ξ| → L x ξ ≤ ENNReal.ofReal δ * (1 + ‖ξ‖ₑ ^ p.toReal) :=
    fun ξ hd => detIntegrand_le_of_det hE4 hθ ha hWt hν x ξ hd
  have hfin_aux : ∀ c : ℝ≥0∞, c ≠ ⊤ → ENNReal.ofReal δ * (1 + c ^ p.toReal) ≠ ⊤ := fun c hc =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc⟩)
  -- `𝒵W(ω,x,·)` is finite
  have hfin : ∀ ξ, Zenv L x ξ ≠ ⊤ := fun ξ => by
    rw [Zenv_eq_ZU]
    exact ne_top_of_le_ne_top (Zaff_ne_top_of_det (L x)
      (fun ζ hd => ne_top_of_le_ne_top (hfin_aux _ enorm_ne_top) (hdet ζ hd)) ξ) (ZU_le_Zaff _ ξ)
  have hR1 : RankOneConvexOn univ (Zenv L x) := citedFonsecaRankOne L hWm x hfin
  have hLm : Measurable (L x) := hWm.comp measurable_prodMk_left
  intro ξ
  exact (le_Renv hR1 (fun ζ => Zenv_le_self L x ζ) ξ).trans (hB (L x) hLm hdet ξ)

omit [MeasurableSpace Ω] in
/-- (𝒵I₂) for `W` of §5, **as in the proof of Corollary 5.1 of the article**: with (E₄)
strengthened by `h < ∞` on `ℝ ∖ {0}`, `W(ω,x,·)` is finite on `{det ≠ 0}`, so `𝒵W(ω,x,·)` is
finite by Lemma A.13 (`lemma_A13`); then Fonseca (b), `𝒵W ≤ 𝓡W` and Ben Belgacem. -/
theorem Zenv_detIntegrand_le_paper [NeZero N] {p : ℝ≥0∞}
    {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ} {h : ℝ → ℝ≥0∞} {γ τ θ ν : ℝ}
    (hE4 : HypE4 h γ τ) (hhfin : ∀ s, s ≠ 0 → h s ≠ ⊤) (hθ : 0 < θ) (hν : 0 < ν) :
    ∃ β : ℝ, 0 < β ∧ ∀ ω, Measurable (uncurry (detIntegrand Wt a h ω)) → (∀ x, a ω x ≤ θ) →
      (∀ x ξ, Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal)) →
      ∀ x ξ, Zenv (detIntegrand Wt a h ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  set δ := max (ν + τ * θ) 1
  have hδ : 0 < δ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨β, hβ, hB⟩ := citedBenBelgacem (N := N) p γ δ hE4.2.1 hδ
  refine ⟨β, hβ, fun ω hWm ha hWt x => ?_⟩
  set L := detIntegrand Wt a h ω
  have hdet : ∀ ξ, γ ≤ |mdet ξ| → L x ξ ≤ ENNReal.ofReal δ * (1 + ‖ξ‖ₑ ^ p.toReal) :=
    fun ξ hd => detIntegrand_le_of_det hE4 hθ ha hWt hν x ξ hd
  -- `W(ω,x,·)` is finite on `{det ≠ 0}`
  have hLfin : ∀ ζ, mdet ζ ≠ 0 → L x ζ ≠ ⊤ := fun ζ hζ =>
    ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top⟩)) (hWt x ζ),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hhfin _ hζ)⟩
  -- `𝒵W(ω,x,·)` is finite, by Lemma A.13
  have hfin : ∀ ξ, Zenv L x ξ ≠ ⊤ := fun ξ => by
    rw [Zenv_eq_ZU]
    exact (lemma_A13 (L x) hLfin ξ).2
  have hR1 : RankOneConvexOn univ (Zenv L x) := citedFonsecaRankOne L hWm x hfin
  have hLm : Measurable (L x) := hWm.comp measurable_prodMk_left
  intro ξ
  exact (le_Renv hR1 (fun ζ => Zenv_le_self L x ζ) ξ).trans (hB (L x) hLm hdet ξ)

/-- The proof of Corollary 5.1: `W` satisfies (I₀), (I₁) (`α = μ`), (𝒵I₂) and (I₄)
(`λ = max{1,1/η} a`). -/
theorem detIntegrand_hyps [NeZero N] {p : ℝ≥0∞}
    (S : DynSystem P N)
    (a : Ω → Sp N → ℝ) (ham : ∀ ω, Measurable (a ω))
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞) (hWtm : ∀ ω, Measurable (uncurry (Wt ω)))
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω)) :
    ∃ β : ℝ, 0 < β ∧
      (∀ᵐ ω ∂P, ∀ z x ξ, detIntegrand Wt a h ω (x + zcast z) ξ = detIntegrand Wt a h (S.T z ω) x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ detIntegrand Wt a h ω x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ, Zenv (detIntegrand Wt a h ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) ∧
      (∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (detIntegrand Wt a h ω) lam) := by
  have hWm := measurable_detIntegrand hWtm ham hE4.1
  obtain ⟨β, hβ, hZ2⟩ := Zenv_detIntegrand_le (Wt := Wt) (a := a) (p := p) hE4 hθ hν
  refine ⟨β, hβ, ?_, ?_, ?_, ?_⟩
  · -- (I₀) from (E₃), (E₇)
    filter_upwards [hE3, hE7] with ω h3 h7 z x ξ
    simp only [detIntegrand, h3, h7]
  · -- (I₁) with `α = μ`
    filter_upwards [hE8] with ω h8 x ξ
    exact (h8 x ξ).1.trans le_self_add
  · -- (𝒵I₂)
    filter_upwards [hE2, hE8] with ω h2 h8
    exact hZ2 ω (hWm ω) (fun x => (h2 x).2) (fun x ξ => (h8 x ξ).2)
  · -- (I₄) with `λ = max{1,1/η} a`
    filter_upwards [hE1, hE2, hE9] with ω h1 h2 h9
    exact ⟨_, h1.const_mul (le_trans zero_le_one (le_max_left _ _)),
      lambdaContinuity_detIntegrand hη (fun x => (h2 x).1) h9⟩

/-- The proof of Corollary 5.1 **as in the article** (finiteness of `𝒵W` by Lemma A.13): `W` satisfies (I₀), (I₁) (`α = μ`), (𝒵I₂) and (I₄)
(`λ = max{1,1/η} a`). -/
theorem detIntegrand_hyps_paper [NeZero N] {p : ℝ≥0∞}
    (S : DynSystem P N)
    (a : Ω → Sp N → ℝ) (ham : ∀ ω, Measurable (a ω))
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ) (hhfin : ∀ s, s ≠ 0 → h s ≠ ⊤)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞) (hWtm : ∀ ω, Measurable (uncurry (Wt ω)))
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω)) :
    ∃ β : ℝ, 0 < β ∧
      (∀ᵐ ω ∂P, ∀ z x ξ, detIntegrand Wt a h ω (x + zcast z) ξ = detIntegrand Wt a h (S.T z ω) x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ detIntegrand Wt a h ω x ξ) ∧
      (∀ᵐ ω ∂P, ∀ x ξ, Zenv (detIntegrand Wt a h ω) x ξ ≤
        ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) ∧
      (∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (detIntegrand Wt a h ω) lam) := by
  have hWm := measurable_detIntegrand hWtm ham hE4.1
  obtain ⟨β, hβ, hZ2⟩ := Zenv_detIntegrand_le_paper (Wt := Wt) (a := a) (p := p) hE4 hhfin hθ hν
  refine ⟨β, hβ, ?_, ?_, ?_, ?_⟩
  · -- (I₀) from (E₃), (E₇)
    filter_upwards [hE3, hE7] with ω h3 h7 z x ξ
    simp only [detIntegrand, h3, h7]
  · -- (I₁) with `α = μ`
    filter_upwards [hE8] with ω h8 x ξ
    exact (h8 x ξ).1.trans le_self_add
  · -- (𝒵I₂)
    filter_upwards [hE2, hE8] with ω h2 h8
    exact hZ2 ω (hWm ω) (fun x => (h2 x).2) (fun x ξ => (h8 x ξ).2)
  · -- (I₄) with `λ = max{1,1/η} a`
    filter_upwards [hE1, hE2, hE9] with ω h1 h2 h9
    exact ⟨_, h1.const_mul (le_trans zero_le_one (le_max_left _ _)),
      lambdaContinuity_detIntegrand hη (fun x => (h2 x).1) h9⟩

/-- **Corollary 5.1** (`Coro-Stochastic-Homog-Theorem`). Under (H₀)–(H₁) and (E₁)–(E₉), the
conclusions of Theorem 3.19 hold for `W = W̃ + a h(det ·)`. The cited results of §5 (Ben Belgacem,
Fonseca (b)) and `CitedZLipschitz`, `CitedMeasureLimit`, `CitedLpDifferentiability` are proved; the measurability of
`a(ω,·)` and `W̃(ω,·,·)` (implicit in the article) is assumed, as well as the fact that `𝒵W` is a
random integrand (`hZj`, the condition under which the article proves the measurability of
`𝒮^ξ(A)`), which replaces the provisional hypotheses `hSm`, `hZm` of Theorem 3.19. -/
theorem coroStochasticHomogDet [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N N p) (hBL : CitedBiLipComposition N N p)
    (hRel : CitedSingularRelaxation N N p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := N) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    -- the function `a`: (E₁)–(E₃)
    (a : Ω → Sp N → ℝ) (ham : ∀ ω, Measurable (a ω))
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    -- the function `h`: (E₄)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ)
    -- the function `W̃`: (E₇)–(E₉)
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
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (detIntegrand Wt a h ω)) ξ ω) := by
  obtain ⟨β, hβ, hI0, hI1, hIZ2, hI4⟩ := detIntegrand_hyps (P := P) S a ham hE1 hη hθ
    hE2 hE3 h hE4 Wt hWtm hE7 hν hE8 hE9
  exact stochasticHomogenizationSingular_of_randomIntegrand hAK hp hCE hBL hRel hOo hOb hR S hHY
    hH0 hH1 (detIntegrand Wt a h) (measurable_detIntegrand hWtm ham hE4.1) hZj hμ hβ hI0 hI1 hIZ2
    hI4

/-! ### Remark 5.2 (`Remark-Det-Constraint`), growth of the limit -/

/-- Remark 5.2, second part: under the hypotheses of Corollary 5.1, `W_lim` (hence `W_hom`) has
`p`-growth (Remark 3.20): the constraint `det ∇u ≠ 0` is relaxed in the limit. -/
theorem coroDet_growth [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N N p) (hBL : CitedBiLipComposition N N p)
    (hRel : CitedSingularRelaxation N N p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := N) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    -- the function `a`: (E₁)–(E₃)
    (a : Ω → Sp N → ℝ) (ham : ∀ ω, Measurable (a ω))
    (hE1 : ∀ᵐ ω ∂P, InClassLambda (a ω))
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hE2 : ∀ᵐ ω ∂P, ∀ x, η ≤ a ω x ∧ a ω x ≤ θ)
    (hE3 : ∀ᵐ ω ∂P, ∀ z x, a ω (x + zcast z) = a (S.T z ω) x)
    -- the function `h`: (E₄)
    (h : ℝ → ℝ≥0∞) {γ τ : ℝ} (hE4 : HypE4 h γ τ)
    -- the function `W̃`: (E₇)–(E₉)
    (Wt : Ω → Sp N → Mat N N → ℝ≥0∞) (hWtm : ∀ ω, Measurable (uncurry (Wt ω)))
    (hE7 : ∀ᵐ ω ∂P, ∀ z x ξ, Wt ω (x + zcast z) ξ = Wt (S.T z ω) x ξ)
    {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hE8 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal μ * ‖ξ‖ₑ ^ p.toReal ≤ Wt ω x ξ ∧
      Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hE9 : ∀ᵐ ω ∂P, LambdaContinuity (Wt ω) (a ω))
    (hZj : Measurable fun q : Ω × Sp N × Mat N N => Zenv (detIntegrand Wt a h q.1) q.2.1 q.2.2) :
    ∃ β : ℝ, 0 < β ∧ ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O,
      ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤
        HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
          (Oeps O S.toZAction H ω) x ξ ∧
      HupperLim p (fun ε => Zenv (Wscaled (detIntegrand Wt a h) ω ε))
          (Oeps O S.toZAction H ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  obtain ⟨β, hβ, hI0, hI1, hIZ2, hI4⟩ := detIntegrand_hyps (P := P) S a ham hE1 hη hθ
    hE2 hE3 h hE4 Wt hWtm hE7 hν hE8 hE9
  obtain ⟨L, hL, hLip⟩ := citedZLipschitz (N := N) (m := N) Fact.out hp β hβ.le
  have hWm := measurable_detIntegrand hWtm ham hE4.1
  have hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (detIntegrand Wt a h ω) x ξ ≤
      Zenv (detIntegrand Wt a h ω) x ζ +
        ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))) :=
    hIZ2.mono fun ω hω => hLip _ (hWm ω) hω
  exact ⟨β, hβ, remark318_bounds hAK hp hCE hBL hRel (citedZLipschitz Fact.out hp) hOo hOb hR
    citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1
    (detIntegrand Wt a h) hWm hμ hβ hI0 hI1 hIZ2 hI4
    (Sxi_aemeasurable_of_randomIntegrand hp S hH1 (fun ω => Zenv (detIntegrand Wt a h ω)) hZj hL hI3)
    (Eventually.of_forall (Zenv_measurableEnough_of_randomIntegrand hZj))⟩


end StochHomog
