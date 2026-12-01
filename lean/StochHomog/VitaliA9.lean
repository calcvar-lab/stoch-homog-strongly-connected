import StochHomog.Prop32
import Homogenization.VitaliEquality

/-!
# Theorem A.9 (Vitali envelope) with the equality, and the equality (4.36)

* `theorem_A9`: Theorem A.9 of the paper, for the Lebesgue measure and the cubes `Q_ρ(x)`.
  The finite Radon measure `ν ≪ 𝓛ᴺ` of (i) is written `ν = g 𝓛ᴺ` with `∫_O g < ∞`
  (Radon–Nikodym); (ii) is the subadditivity on a.e. partitions. Conclusion:
  `lim_{ρ→0} S(Q_ρ(·))/𝓛ᴺ(Q_ρ(·))` exists a.e. in `O`, is measurable, integrable on `O`, and
  `S^*(A) = ∫_A lim_{ρ→0} S(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) dx` for every open `A ⊆ O`.
  The proof is in the library `Homogenization` (`vitaliEnvelope_full`, file `VitaliEquality.lean`:
  `S^*(A) ≤ ∫_A` in `Vitali.lean`, the reverse inequality in `VitaliEquality.lean`).
* `prop32_step3_eq`: the equality (4.36) of Step 3 of the proof of Proposition 3.2,
  `m̄^{ω,*}_u(O) = ∫_O lim_{ρ→0} m̄^ω_u(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) dx` (the proof of Proposition 3.2 only
  uses the inequality `≤`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- **Theorem A.9** (`Vitali-Envelope-Prop2`). -/
theorem theorem_A9 [NeZero N] {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (S : Set (Sp N) → ℝ≥0∞) (g : Sp N → ℝ≥0∞) (hg : Measurable g) (hgO : ∫⁻ x in O, g x < ⊤)
    (hi : ∀ A, IsOpen A → A ⊆ O → S A ≤ ∫⁻ x in A, g x)
    (hii : ∀ A B C, IsOpen A → IsOpen B → IsOpen C → A ⊆ O → Disjoint B C → B ∪ C ⊆ A →
      volume (A \ (B ∪ C)) = 0 → S A ≤ S B + S C) :
    ∃ dS : Sp N → ℝ≥0∞, Measurable dS ∧ (∀ᵐ x ∂(volume.restrict O), dS x < ⊤) ∧
      (∫⁻ x in O, dS x < ⊤) ∧
      (∀ᵐ x ∂(volume.restrict O),
        Tendsto (fun ρ => S (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 (dS x))) ∧
      ∀ A, IsOpen A → A ⊆ O → vitaliEnv S A = ∫⁻ x in A, dS x :=
  ⟨lowDeriv S O, vitaliEnvelope_full hOo hOb hg hgO hi hii⟩

/-- **Equality (4.36)** (Step 3 of the proof of Proposition 3.2), under (C₄):
`m̄^{ω,*}_u(O) = ∫_O lim_{ρ→0} m̄^ω_u(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) dx`, the limit existing a.e. -/
theorem prop32_step3_eq [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (Oe : ℝ → Set (Sp N))
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {β : ℝ}
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) :
    ∃ dS : Sp N → ℝ≥0∞,
      (∀ᵐ x ∂(volume.restrict O),
        Tendsto (fun ρ => mbar W Oe u (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 (dS x))) ∧
      vitaliEnv (mbar W Oe u) O = ∫⁻ x in O, dS x := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set Gβ : Mat m N → ℝ≥0∞ := fun ξ => ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) with hGβ
  have hGβm : Measurable Gβ :=
    measurable_const.mul (measurable_const.add (measurable_enorm.pow_const _))
  set g : Sp N → ℝ≥0∞ := fun y => Gβ (u.measurableGrad y)
  have hgm : Measurable g := hGβm.comp u.measurableGrad_measurable
  have hgO : ∫⁻ y in O, g y < ⊤ := by
    rw [← W1p.lintegral_G_grad_eq_measurableGrad u Gβ hOo]
    exact lintegral_growth_lt_top hp hp0 hOb u β
  have hdom : ∀ A, IsOpen A → A ⊆ O → mbar W Oe u A ≤ ∫⁻ x in A, g x := by
    intro A hA hAO
    rw [← W1p.lintegral_G_grad_eq_measurableGrad_on u Gβ hOo.measurableSet hA.measurableSet hAO]
    exact mbar_le_growth hC4 Oe u A
  have hsubadd : ∀ A U V, IsOpen A → IsOpen U → IsOpen V → A ⊆ O → Disjoint U V → U ∪ V ⊆ A →
      volume (A \ (U ∪ V)) = 0 → mbar W Oe u A ≤ mbar W Oe u U + mbar W Oe u V :=
    fun A U V _ hU hV _ hUV hUVA hnull => mbar_subadd W Oe u hU hV hUV hUVA hnull
  obtain ⟨dS, -, -, -, hdS, henv⟩ := theorem_A9 hOo hOb (mbar W Oe u) g hgm hgO hdom hsubadd
  exact ⟨dS, hdS, henv O hOo le_rfl⟩

end StochHomog
