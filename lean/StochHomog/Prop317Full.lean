import StochHomog.FinalWhom
import StochHomog.Envelopes.Dacorogna

/-!
# Proposition 3.17 (b) and Remark 3.20 (b) with the quasiconvexity of the paper

`prop316_quasiconvex` tests the quasiconvexity of `W_hom(ω,·)` on the unit cube. The definition
of the paper (`IsQuasiconvex`: every bounded open `D` with `𝓛ᴺ(∂D) = 0`) follows, for a finite
continuous function, from the unit-cube inequality (`isQuasiconvex_of_quasiconvex`: rescaling
of `Aff₀` test functions, then `isQuasiconvex_of_aff`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

theorem preimage_affMap_inv_cube {ρ : ℝ} (hρ : 0 < ρ) (c : Sp N) :
    affMap ρ⁻¹ c ⁻¹' cube ρ (0 : Sp N) = cube 1 c := by
  ext x
  simp only [affMap, inv_inv, mem_preimage, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply, zero_sub, zero_add]
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h i
    constructor <;> nlinarith
  · intro h i
    obtain ⟨h1, h2⟩ := h i
    constructor <;> nlinarith

/-- A finite continuous function quasiconvex on the unit cube (`Quasiconvex`) is quasiconvex in
the sense of the paper (`IsQuasiconvex`). -/
theorem isQuasiconvex_of_quasiconvex [NeZero N] {f : Mat m N → ℝ≥0∞} (hq : Quasiconvex f)
    (hfin : ∀ ξ, f ξ ≠ ⊤) (hc : Continuous f) : IsQuasiconvex f := by
  refine isQuasiconvex_of_aff hfin hc fun ρ hρ ξ ψ hψ => ?_
  set c : Sp N := fun _ => 1 / 2
  have hr : 0 < ρ⁻¹ := inv_pos.2 hρ
  obtain ⟨⟨K, hK⟩, h0, -⟩ := hψ
  have hYc : (Ycube : Set (Sp N)) = affMap ρ⁻¹ c ⁻¹' cube ρ 0 := by
    rw [preimage_affMap_inv_cube hρ]; rfl
  have hφ : zcopy ψ ρ⁻¹ c ∈ (W1inf0 Ycube : Set (Sp N → Tgt m)) := by
    refine ⟨⟨K, zcopy_lipschitz hr c hK⟩, fun x hx => ?_⟩
    rw [hYc] at hx
    simp only [zcopy, h0 _ hx, smul_zero]
  have h := hq ξ _ hφ
  rw [hYc, lintegral_zcopy_set hr c (isOpen_cube ρ 0).measurableSet f ψ ξ] at h
  rw [volume_cube, ← ENNReal.ofReal_pow hρ.le]
  have hpos : (0 : ℝ) < ρ ^ N := pow_pos hρ N
  calc f ξ * ENNReal.ofReal (ρ ^ N)
      ≤ ENNReal.ofReal (ρ⁻¹ ^ N) * (∫⁻ y in cube ρ 0, f (ξ + fderiv ℝ ψ y)) *
          ENNReal.ofReal (ρ ^ N) := by gcongr
    _ = ∫⁻ y in cube ρ 0, f (ξ + fderiv ℝ ψ y) := by
        rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, inv_pow,
          mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition 3.17 (b)**, with the quasiconvexity of the paper: for a.e. `ω` and every
`x ∈ O`, `W_hom(ω,·)` (`= W_lim(ω,x,·)`) is quasiconvex. Hypotheses of the paper. -/
theorem prop317_b_complete [NeZero N] [IsProbabilityMeasure P]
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
    ∀ᵐ ω ∂P, ∀ x ∈ O,
      IsQuasiconvex (fun ξ => HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ) := by
  obtain ⟨hb, hq⟩ := prop317_complete hp hp1 hOo hOb hLipO S hHY hH0 hH1 W hWj hα hβ hL hI0 hI1
    hI2 hI3
  have hc := Whom_continuous_complete hp hOo hOb S hHY hH1 W hWj hα hβ hL hI0 hI1 hI2 hI3
  filter_upwards [hb, hq, hc] with ω hbω hqω hcω x hx
  obtain ⟨c, -, hcb⟩ := hbω
  refine isQuasiconvex_of_quasiconvex (hqω x hx) (fun ξ => ?_) (hcω x hx)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top⟩)) (hcb ξ x hx).2

/-- **Remark 3.20 (b)**, with the quasiconvexity of the paper. -/
theorem remark320_b_complete [NeZero N] [IsProbabilityMeasure P]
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
    ∀ᵐ ω ∂P, ∀ x ∈ O, IsQuasiconvex (fun ξ =>
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ) := by
  obtain ⟨hb, hq⟩ := remark320_complete hp hp1 hOo hOb hLipO S hHY hH0 hH1 W hWj hα hβ hI0 hI1
    hIZ2 hI4
  have hc := WhomSing_continuous_complete hp hOo hOb S hHY hH1 W hWj hα hβ hI0 hI1 hIZ2
  filter_upwards [hb, hq, hc] with ω hbω hqω hcω x hx
  obtain ⟨c, -, hcb⟩ := hbω
  refine isQuasiconvex_of_quasiconvex (hqω x hx) (fun ξ => ?_) (hcω x hx)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top⟩)) (hcb ξ x hx).2

end StochHomog
