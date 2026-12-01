import StochHomog.HypH0
import Homogenization.HomothetyMollify
import Homogenization.Scaling

/-!
# Lemma 3.14 (`Lemma-Cell-Extension`): (H₀) implies (C₂)

Cited results:
* `CitedCellExtension`: the extension theorem (Theorem `Extension-Theorem`,
  [Cioranescu–Saint Jean Paulin], [Acerbi–Chiadò Piat–Dal Maso–Percivale]);
* `CitedBiLipComposition`: composition of a Sobolev function with a bi-Lipschitz map, with the
  estimates (`Proof-Lemma-Cell-Extension-Change-Var`) (the change of variables formula and
  [Ziemer, Theorem 2.2.2]); the paper uses it without reference.

This file contains the affine changes of variables (Step 2, rescaling) and the cited statements.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

variable (N m) in
/-- **Cited result: the extension theorem** (`Extension-Theorem`): for an open `H ⊆ ]0,1[ᴺ` with
Lipschitz boundary, `cl H ∩ ∂Y = ∅` and `]0,1[ᴺ ∖ cl H` connected, there are `C_H ≥ 1` and an
extension operator `P_H : W^{1,p}(]0,1[ᴺ ∖ cl H) → W^{1,p}(]0,1[ᴺ)` with (`Extension-Theorem-Eq`).
(Linearity is not needed below: `P_H(0) = 0` a.e. follows from the estimates.) -/
def CitedCellExtension [NeZero N] (p : ℝ≥0∞) : Prop :=
  ∀ H : Set (Sp N), IsOpen H → H ⊆ cubeK 1 → HasLipschitzBoundary H →
    Disjoint (closure H) (frontier (cubeK (N := N) 1)) → IsConnected (cubeK 1 \ closure H) →
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ P : W1p N m p (cubeK 1 \ closure H) → W1p N m p (cubeK 1),
      IsExtension C P

variable (N m) in
/-- **Cited result: bi-Lipschitz changes of variables in `W^{1,p}`**: if `Φ` is `L`-bi-Lipschitz
on the open set `U` (`L ≥ 1`) and `Φ(U) = V` is open, then for `f ∈ W^{1,p}(V;ℝᵐ)`,
`f ∘ Φ ∈ W^{1,p}(U;ℝᵐ)` with
`‖f ∘ Φ‖_{Lᵖ(U)} ≤ L^{N/p}‖f‖_{Lᵖ(V)}` and `‖∇(f ∘ Φ)‖_{Lᵖ(U)} ≤ L^{1+N/p}‖∇f‖_{Lᵖ(V)}`. -/
def CitedBiLipComposition (p : ℝ≥0∞) : Prop :=
  ∀ (U V : Set (Sp N)) (Φ : Sp N → Sp N) (L : ℝ), IsOpen U → IsOpen V → 1 ≤ L →
    BiLipOn Φ U L → Φ '' U = V → ∀ f : W1p N m p V,
      ∃ g : W1p N m p U, (∀ x ∈ U, g.toFun x = f.toFun (Φ x)) ∧
        eLpNorm g.toFun p (volume.restrict U) ≤
          ENNReal.ofReal L ^ (N / p.toReal) * eLpNorm f.toFun p (volume.restrict V) ∧
        eLpNorm g.grad p (volume.restrict U) ≤
          ENNReal.ofReal L ^ (1 + N / p.toReal) * eLpNorm f.grad p (volume.restrict V)

/-! ### Affine changes of variables `y ↦ s y + b` -/

/-- `∫_{A⁻¹(V)} F(A y) dy = s^{-N} ∫_V F` for `A(y) = s y + b`, `s > 0`. -/
theorem setLIntegral_comp_affine (F : Sp N → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (b : Sp N)
    {V : Set (Sp N)} (hV : MeasurableSet V) :
    ∫⁻ y in (fun y => s • y + b) ⁻¹' V, F (s • y + b) =
      ENNReal.ofReal |(s ^ N)⁻¹| * ∫⁻ x in V, F x := by
  have hV' : MeasurableSet ((fun y : Sp N => s • y + b) ⁻¹' V) :=
    (show Measurable fun y : Sp N => s • y + b by fun_prop) hV
  rw [setLIntegral_comp_smul_add F hs b hV']
  congr 1
  have hset : {y : Sp N | s⁻¹ • (y + -b) ∈ (fun y : Sp N => s • y + b) ⁻¹' V} = V := by
    ext y
    change s • (s⁻¹ • (y + -b)) + b ∈ V ↔ y ∈ V
    rw [smul_inv_smul₀ hs.ne', neg_add_cancel_right]
  rw [hset, lintegral_indicator hV]

theorem quasiMeasurePreserving_affine {s : ℝ} (hs : s ≠ 0) (b : Sp N) :
    Measure.QuasiMeasurePreserving (fun y : Sp N => s • y + b) volume volume := by
  have h1 := Measure.quasiMeasurePreserving_smul (volume : Measure (Sp N)) hs
  have h2 := (measurePreserving_add_right (volume : Measure (Sp N)) b).quasiMeasurePreserving
  exact h2.comp h1

/-- `‖F ∘ A‖_{Lᵖ(A⁻¹V)} = s^{-N/p} ‖F‖_{Lᵖ(V)}`. -/
theorem eLpNorm_comp_affine {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ⊤) (F : Sp N → E) {s : ℝ} (hs : 0 < s) (b : Sp N) {V : Set (Sp N)}
    (hV : MeasurableSet V) :
    eLpNorm (fun y => F (s • y + b)) p (volume.restrict ((fun y => s • y + b) ⁻¹' V)) =
      ENNReal.ofReal |(s ^ N)⁻¹| ^ (1 / p.toReal) * eLpNorm F p (volume.restrict V) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp,
    setLIntegral_comp_affine (fun x => ‖F x‖ₑ ^ p.toReal) hs b hV,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- `f ∘ A ∈ W^{1,p}(A⁻¹V)` with `∇(f ∘ A) = s (∇f) ∘ A`, for `A(y) = s y + b`, `s > 0`. -/
noncomputable def W1p.compAffine {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {V : Set (Sp N)}
    (hV : IsOpen V) (f : W1p N m p V) {s : ℝ} (hs : 0 < s) (b : Sp N) :
    W1p N m p ((fun y => s • y + b) ⁻¹' V) where
  toFun := fun y => f.toFun (s • y + b)
  grad := fun y => s • f.grad (s • y + b)
  memLp := by
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    refine ⟨f.memLp.1.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_affine hs.ne' b).restrict (mapsTo_preimage _ _)), ?_⟩
    rw [eLpNorm_comp_affine hp0 hp _ hs b hV.measurableSet]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      f.memLp.2
  memLp_grad := by
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hm : MemLp (fun y => f.grad (s • y + b)) p
        (volume.restrict ((fun y => s • y + b) ⁻¹' V)) := by
      refine ⟨f.memLp_grad.1.comp_quasiMeasurePreserving
        ((quasiMeasurePreserving_affine hs.ne' b).restrict (mapsTo_preimage _ _)), ?_⟩
      rw [eLpNorm_comp_affine hp0 hp _ hs b hV.measurableSet]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top) f.memLp_grad.2
    exact hm.const_smul s
  weak := by
    have h := ((f.weak.comp_add_set b).comp_smul_set hs.ne').const_smul s
    have e1 : (s • ·) ⁻¹' ((· + b) ⁻¹' V) = (fun y : Sp N => s • y + b) ⁻¹' V := rfl
    rw [e1] at h
    convert h using 2 with y
    rw [smul_inv_smul₀ hs.ne']

end StochHomog
