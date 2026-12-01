import StochHomog.Prop316ii
import Homogenization.SepConvex

/-!
# §5 — Applications: singular integrands of determinant type

`m = N` and `W(ω,x,ξ) = W̃(ω,x,ξ) + a(ω,x) h(det ξ)`
(eq. (`Det-Funct-SinGuLar-RelAxAtIon-TheORem-Appl`)).

* hypotheses (E₁)–(E₉) on `a`, `h`, `W̃`, (E_det), (I₄) for `W`;
* **Remark 5.2** (`Remark-Det-Constraint`): `hInv_E4`, `detIntegrand_eq_top_iff`,
  `det_ne_zero_of_intEnergy_lt_top`;
* statements of the cited results used in §5: Ben Belgacem's lemma (`BenBelgacem-lemma`,
  proved in `CitedBenBelgacem.lean`) and Proposition `FonsecaProperties`(b) (proved in
  `CitedFonseca.lean`).

**Corollary 5.1** itself is in `DetFinite.lean` (`coroStochasticHomogDet`): the finiteness of
`𝒵W`, obtained in the article from the Dacorogna–Ribeiro lemma, is proved there by piecewise
affine pyramids, so that the Dacorogna–Ribeiro lemma is not needed.

The rank-one convex envelope `Renv` (`𝓡f`) and its basic lemmas are copied (with attribution)
from the formalization of O. Anza Hafsa, J.-P. Mandallena, *Relaxation and 3D-2D passage with
determinant type constraints* (project `Passage 3d-2d-det`,
file `det3d2d/Det3D2D/Section3/RankOneEnvelope.lean`); that folder is not modified.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

/-! ### The rank-one convex envelope (copied from `Passage 3d-2d-det`) -/

/-- **`𝓡f`**: the greatest rank-one convex function `≤ f`.
(Copied from `Det3D2D.Sec3.Renv`, project `Passage 3d-2d-det`.) -/
noncomputable def Renv (f : Mat m N → ℝ≥0∞) : Mat m N → ℝ≥0∞ :=
  ⨆ (g : Mat m N → ℝ≥0∞) (_ : RankOneConvexOn univ g ∧ g ≤ f), g

/-- (Copied from `Det3D2D.Sec3.Renv_le`.) -/
lemma Renv_le (f : Mat m N → ℝ≥0∞) : Renv f ≤ f := fun ξ => by
  simp only [Renv, iSup_apply]
  exact iSup₂_le fun g hg => hg.2 ξ

/-- (Copied from `Det3D2D.Sec3.le_Renv`.) -/
lemma le_Renv {f g : Mat m N → ℝ≥0∞} (hg : RankOneConvexOn univ g) (hgf : g ≤ f) :
    g ≤ Renv f := fun ξ => by
  simp only [Renv, iSup_apply]
  exact le_iSup₂_of_le g ⟨hg, hgf⟩ le_rfl

/-- (Copied from `Det3D2D.Sec3.rankOneConvexOn_Renv`.) -/
lemma rankOneConvexOn_Renv (f : Mat m N → ℝ≥0∞) : RankOneConvexOn univ (Renv f) := by
  intro A _ d hd ν hν s t ht
  simp only [Renv, iSup_apply]
  refine iSup₂_le fun g hg => (hg.1 A (mem_univ _) d hd ν hν s t ht).trans ?_
  gcongr
  · exact le_iSup₂_of_le g hg le_rfl
  · exact le_iSup₂_of_le g hg le_rfl

/-! ### The determinant -/

/-- `det ξ` for `ξ ∈ 𝕄^{N×N}`. -/
noncomputable def mdet (ξ : Mat N N) : ℝ := ξ.det

theorem continuous_mdet : Continuous (mdet (N := N)) := ContinuousLinearMap.continuous_det

theorem measurable_mdet : Measurable (mdet (N := N)) := continuous_mdet.measurable

/-! ### Cited results (Appendix) -/

/-- **Lemma `BenBelgacem-lemma`** (Ben Belgacem). If `|det ξ| ≥ γ ⇒ L(ξ) ≤ δ̃(1+|ξ|ᵖ)`, then
`𝓡L(ξ) ≤ β(1+|ξ|ᵖ)`. The constant `β` depends only on `γ, δ̃` (and `N, p`), not on `L`: this
uniformity, which holds in Ben Belgacem's proof, is used in the proof of Corollary 5.1 (where
`L = W(ω,x,·)` and `β` must not depend on `(ω,x)`), so it is made explicit here. -/
def CitedBenBelgacem (N : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ γ δ : ℝ, 0 < γ → 0 < δ → ∃ β : ℝ, 0 < β ∧ ∀ L : Mat N N → ℝ≥0∞, Measurable L →
    (∀ ξ, γ ≤ |mdet ξ| → L ξ ≤ ENNReal.ofReal δ * (1 + ‖ξ‖ₑ ^ p.toReal)) →
    ∀ ξ, Renv L ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)

/-- **Proposition `FonsecaProperties`(b)**: if `𝒵L(x,·)` is finite, it is rank-one convex. -/
def CitedFonsecaRankOne (N m : ℕ) : Prop :=
  ∀ L : Sp N → Mat m N → ℝ≥0∞, Measurable (uncurry L) → ∀ x : Sp N,
    (∀ ξ, Zenv L x ξ ≠ ⊤) → RankOneConvexOn univ (Zenv L x)

/-! ### Elementary facts on `𝒵L` and on the class `Λ` -/

/-- `𝒵L(x,ξ) ≤ L(x,ξ)` (take `φ = 0`). -/
theorem Zenv_le_self (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (ξ : Mat m N) :
    Zenv L x ξ ≤ L x ξ := by
  refine (iInf₂_le (0 : Sp N → Tgt m) ⟨⟨0, LipschitzWith.const 0⟩, fun _ _ => rfl⟩).trans ?_
  have h0 : (fun y : Sp N => L x (ξ + fderiv ℝ (0 : Sp N → Tgt m) y)) = fun _ => L x ξ := by
    funext y; simp
  rw [h0, setLIntegral_const, volume_Ycube, mul_one]

/-- `Λ` is stable under multiplication by a nonnegative constant. -/
theorem InClassLambda.const_mul {lam : Sp N → ℝ} (h : InClassLambda lam) {c : ℝ} (hc : 0 ≤ c) :
    InClassLambda (fun x => c * lam x) := by
  obtain ⟨hL, hnn, δ₀, hδ₀, hK⟩ := h
  refine ⟨hL.const_mul c, fun x => mul_nonneg hc (hnn x), δ₀, hδ₀, fun U hU hUb hUf δ hδ => ?_⟩
  obtain ⟨K, hKc, hKU, hKf, hKv, hKl⟩ := hK U hU hUb hUf δ hδ
  exact ⟨K, hKc, hKU, hKf, hKv, continuousOn_const.mul hKl⟩

/-! ### The integrand of §5 -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `W(ω,x,ξ) = W̃(ω,x,ξ) + a(ω,x) h(det ξ)`, eq. (`Det-Funct-SinGuLar-RelAxAtIon-TheORem-Appl`). -/
noncomputable def detIntegrand (Wt : Ω → Sp N → Mat N N → ℝ≥0∞) (a : Ω → Sp N → ℝ)
    (h : ℝ → ℝ≥0∞) (ω : Ω) (x : Sp N) (ξ : Mat N N) : ℝ≥0∞ :=
  Wt ω x ξ + ENNReal.ofReal (a ω x) * h (mdet ξ)

/-- Condition (E₄): `h` Borel and `h(s) ≤ τ` for `|s| ≥ γ`. -/
def HypE4 (h : ℝ → ℝ≥0∞) (γ τ : ℝ) : Prop :=
  Measurable h ∧ 0 < γ ∧ 0 < τ ∧ ∀ s, γ ≤ |s| → h s ≤ ENNReal.ofReal τ

omit [MeasurableSpace Ω] in
/-- (E_det): `|det ξ| ≥ γ ⇒ W(ω,x,ξ) ≤ δ̃(1+|ξ|ᵖ)` with `δ̃ = max{ν+τθ,1}`. -/
theorem detIntegrand_le_of_det {p : ℝ≥0∞} {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ}
    {h : ℝ → ℝ≥0∞} {γ τ θ ν : ℝ} (hE4 : HypE4 h γ τ) (hθ : 0 < θ) {ω : Ω}
    (ha : ∀ x, a ω x ≤ θ) (hWt : ∀ x ξ, Wt ω x ξ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hν : 0 < ν) (x : Sp N) (ξ : Mat N N) (hd : γ ≤ |mdet ξ|) :
    detIntegrand Wt a h ω x ξ ≤
      ENNReal.ofReal (max (ν + τ * θ) 1) * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  have h1 : (1 : ℝ≥0∞) ≤ 1 + ‖ξ‖ₑ ^ p.toReal := le_self_add
  calc detIntegrand Wt a h ω x ξ
      ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal) + ENNReal.ofReal θ * ENNReal.ofReal τ :=
        add_le_add (hWt x ξ) (mul_le_mul' (ENNReal.ofReal_le_ofReal (ha x)) (hE4.2.2.2 _ hd))
    _ ≤ ENNReal.ofReal ν * (1 + ‖ξ‖ₑ ^ p.toReal) +
          ENNReal.ofReal (τ * θ) * (1 + ‖ξ‖ₑ ^ p.toReal) := by
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_mul hθ.le, mul_comm θ]
        exact le_mul_of_one_le_right' h1
    _ = ENNReal.ofReal (ν + τ * θ) * (1 + ‖ξ‖ₑ ^ p.toReal) := by
        rw [← add_mul, ← ENNReal.ofReal_add hν.le (mul_nonneg hE4.2.2.1.le hθ.le)]
    _ ≤ _ := by gcongr; exact le_max_left _ _

omit [MeasurableSpace Ω] in
/-- (I₄) for `W` of §5, with `λ = max{1,1/η} a` (proof of Corollary 5.1). -/
theorem lambdaContinuity_detIntegrand {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ}
    {h : ℝ → ℝ≥0∞} {η : ℝ} (hη : 0 < η) {ω : Ω} (ha : ∀ x, η ≤ a ω x)
    (hE9 : LambdaContinuity (Wt ω) (a ω)) :
    LambdaContinuity (detIntegrand Wt a h ω) (fun x => max 1 (1 / η) * a ω x) := by
  intro x₁ x₂ ξ
  simp only [detIntegrand]
  generalize hA : Wt ω x₁ ξ = A
  generalize hB : Wt ω x₂ ξ = B
  generalize hH : h (mdet ξ) = H
  have hW := hE9 x₁ x₂ ξ
  rw [hA, hB] at hW
  set M := max 1 (1 / η) with hMdef
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have ha2 : 0 ≤ a ω x₂ := hη.le.trans (ha x₂)
  set d := ENNReal.ofReal |a ω x₁ - a ω x₂|
  have hd : ENNReal.ofReal |M * a ω x₁ - M * a ω x₂| = ENNReal.ofReal M * d := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hM0, ENNReal.ofReal_mul hM0]
  have ha1 : ENNReal.ofReal (a ω x₁) ≤ ENNReal.ofReal (a ω x₂) + d := by
    rw [← ENNReal.ofReal_add ha2 (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a ω x₁ - a ω x₂)])
  have hH' : H ≤ ENNReal.ofReal M * (ENNReal.ofReal (a ω x₂) * H) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M * ENNReal.ofReal (a ω x₂) := by
      rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = 1 / η * η := by field_simp
        _ ≤ M * a ω x₂ := mul_le_mul (le_max_right _ _) (ha x₂) hη.le hM0
    calc H = 1 * H := (one_mul H).symm
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left h1 H
  have hM1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hkey : 1 + B + H ≤ ENNReal.ofReal M * (1 + (B + ENNReal.ofReal (a ω x₂) * H)) := by
    rw [mul_add, mul_add, ← add_assoc]
    refine add_le_add (add_le_add ?_ ?_) hH'
    · simpa using hM1
    · exact le_mul_of_one_le_left' hM1
  rw [hd]
  calc A + ENNReal.ofReal (a ω x₁) * H
      ≤ (d * (1 + B) + B) + (ENNReal.ofReal (a ω x₂) + d) * H := add_le_add hW (by gcongr)
    _ = d * (1 + B + H) + (B + ENNReal.ofReal (a ω x₂) * H) := by ring
    _ ≤ d * (ENNReal.ofReal M * (1 + (B + ENNReal.ofReal (a ω x₂) * H))) +
          (B + ENNReal.ofReal (a ω x₂) * H) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace Ω] in
theorem measurable_detIntegrand {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ}
    {h : ℝ → ℝ≥0∞} (hWtm : ∀ ω, Measurable (uncurry (Wt ω))) (ham : ∀ ω, Measurable (a ω))
    (hhm : Measurable h) (ω : Ω) : Measurable (uncurry (detIntegrand Wt a h ω)) :=
  (hWtm ω).add ((ENNReal.measurable_ofReal.comp ((ham ω).comp measurable_fst)).mul
    (hhm.comp (measurable_mdet.comp measurable_snd)))

/-! ### Remark 5.2 (`Remark-Det-Constraint`) -/

/-- `h(s) = 1/|s|` for `s ≠ 0`, `h(0) = ∞`. -/
noncomputable def hInv (s : ℝ) : ℝ≥0∞ := if s = 0 then ⊤ else ENNReal.ofReal (1 / |s|)

/-- `hInv` verifies (E₄) with `τ = 1/γ`, for any `γ > 0`. -/
theorem hInv_E4 {γ : ℝ} (hγ : 0 < γ) : HypE4 hInv γ (1 / γ) := by
  refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id.abs)), hγ,
    by positivity, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hs; linarith
  rw [hInv, if_neg hs0]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hγ hs)

omit [MeasurableSpace Ω] in
/-- With `h = hInv`, `a > 0` and `W̃` finite: `W(ω,x,ξ) = ∞ ⇔ det ξ = 0`. -/
theorem detIntegrand_eq_top_iff {Wt : Ω → Sp N → Mat N N → ℝ≥0∞} {a : Ω → Sp N → ℝ} {ω : Ω}
    {x : Sp N} (hWt : ∀ ξ, Wt ω x ξ ≠ ⊤) (ha : 0 < a ω x) (ξ : Mat N N) :
    detIntegrand Wt a hInv ω x ξ = ⊤ ↔ mdet ξ = 0 := by
  simp only [detIntegrand, hInv]
  by_cases h0 : mdet ξ = 0
  · simp [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']
  · simp only [h0, if_false, iff_false]
    exact ENNReal.add_ne_top.2 ⟨hWt ξ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

omit [MeasurableSpace Ω] in
/-- Remark 5.2: `I_ε(ω,u) < ∞ ⇒ det ∇u ≠ 0` a.e. on `O_ε(ω)` (when `W` is given by
(`Det-Funct-SinGuLar-RelAxAtIon-TheORem-Appl`) with `h = hInv`, `a(ω,·) > 0`, `W̃(ω,·,·)` finite). -/
theorem det_ne_zero_of_intEnergy_lt_top {p : ℝ≥0∞} {Wt : Ω → Sp N → Mat N N → ℝ≥0∞}
    {a : Ω → Sp N → ℝ} (hWtm : ∀ ω, Measurable (uncurry (Wt ω))) (ham : ∀ ω, Measurable (a ω))
    {ω : Ω} (hWt : ∀ x ξ, Wt ω x ξ ≠ ⊤) (ha : ∀ x, 0 < a ω x)
    (Oe : ℝ → Set (Sp N)) (ε : ℝ) (u : W1p N N p (Oe ε))
    (hI : intEnergy (Wscaled (detIntegrand Wt a hInv) ω) Oe ε u < ⊤) :
    ∀ᵐ x ∂(volume.restrict (Oe ε)), mdet (u.grad x) ≠ 0 := by
  have hWm := measurable_detIntegrand hWtm ham (hInv_E4 one_pos).1 ω
  have hm : AEMeasurable (fun x => Wscaled (detIntegrand Wt a hInv) ω ε x (u.grad x))
      (volume.restrict (Oe ε)) :=
    hWm.comp_aemeasurable ((measurable_const_smul ε⁻¹).aemeasurable.prodMk
      u.memLp_grad.1.aemeasurable)
  filter_upwards [ae_lt_top' hm hI.ne] with x hx
  exact fun h0 => hx.ne ((detIntegrand_eq_top_iff (hWt _) (ha _) _).2 h0)

end StochHomog
