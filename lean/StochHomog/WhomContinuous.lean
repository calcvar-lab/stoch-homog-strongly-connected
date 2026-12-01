import StochHomog.Prop316ii

/-!
# Theorems 3.16 and 3.19: continuity of `W_hom(ω,·)` and the ergodic case for every `ξ`

The statements of Theorems 3.16 and 3.19 of the paper contain two properties of `W_hom` that
are only implicit in `stochasticHomogenization` / `homog_limit`:

* `W_hom(ω,·)` is continuous: in the paper, `W_hom` is the continuous version constructed in
  the proof of Theorem 3.16 (eq. (4.58)); here it is the limit
  `W_lim(ω,x,ξ) = 𝓗-lim`, independent of `x ∈ O`, and we prove that `ξ ↦ W_lim(ω,x,ξ)` is
  continuous for a.e. `ω` (`homog_limit_continuous`), by the Lipschitz-type estimate of Step 2
  (the argument already used for Proposition 3.17 (b));
* in the ergodic case, `W_hom(ω,ξ) = W_hom(ξ)` **for a.e. `ω` and every `ξ`** (the null set does
  not depend on `ξ`): `homog_limit_ergodic`. The formula for the conditional expectation only
  gives, for each `ξ`, an equality for a.e. `ω` (`Whom_ae_eq_of_ergodic`); one passes to every
  `ξ` with the continuity of `W_lim(ω,x,·)` and a dense sequence (as in the proof of
  Proposition 3.17 with `ℚ^{mN}`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Theorems 3.16 and 3.19: continuity of `W_hom(ω,·)`** (for a general integrand `V`
satisfying (I₀)–(I₃); `V = W` in Theorem 3.16, `V = 𝒵W` in Theorem 3.19): for a.e. `ω` and
every `x ∈ O`, `ξ ↦ W_lim(ω,x,ξ)` is continuous. -/
theorem homog_limit_continuous [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, V ω (x + zcast z) ξ = V (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ V ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, V ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p V (E S.toZAction H) ξ A) P) :
    ∀ᵐ ω ∂P, ∀ x ∈ O,
      Continuous (fun ξ => HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  obtain ⟨hlim, -⟩ := homog_limit hAK hp hOo hOb S hHY V hα hβ hL hI0 hI1 hI2 hI3 hSm
  filter_upwards [hlim, hI1, hI2, hI3] with ω hℓ h1 h2 h3 x₀ hx₀
  choose ℓ hT hH using hℓ
  have hfℓ : ∀ ξ, HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x₀ ξ =
      ENNReal.ofReal (ℓ ξ) := fun ξ => (hH ξ x₀ hx₀).1
  have hℓc : Continuous ℓ := by
    rw [Metric.continuous_iff]
    intro ξ e he
    have hc := ((continuous_lipMod_right L α β p.toReal (by linarith) ξ).max
      (continuous_lipMod_left L α β p.toReal (by linarith) ξ)).continuousAt (x := ξ)
    have h0 : max (lipMod L α β p.toReal ξ ξ) (lipMod L α β p.toReal ξ ξ) = 0 := by
      simp [lipMod]
    rw [ContinuousAt, h0] at hc
    obtain ⟨d, hd, hdd⟩ := Metric.tendsto_nhds_nhds.1 hc (e / 2) (by positivity)
    refine ⟨d, hd, fun ζ hζ => ?_⟩
    have hle := abs_limit_sub_le (V := V) (Ee := E S.toZAction H) (ω := ω)
      hL hα hβ hq h1 h2 h3 x₀ (hT ζ x₀ hx₀ 1 one_pos) (hT ξ x₀ hx₀ 1 one_pos)
    have := hdd hζ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_of_le_left
      (lipMod_nonneg hL hα hβ _ _))] at this
    rw [Real.dist_eq]
    calc |ℓ ζ - ℓ ξ| ≤ max (lipMod L α β p.toReal ζ ξ) (lipMod L α β p.toReal ξ ζ) := hle
      _ = max (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ) := max_comm _ _
      _ < e := by linarith
  have : (fun ξ => HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x₀ ξ) =
      fun ξ => ENNReal.ofReal (ℓ ξ) := funext hfℓ
  rw [this]
  exact ENNReal.continuous_ofReal.comp hℓc

/-- The deterministic `W_hom(ξ) = inf_k k^{-N} 𝔼[𝒮^ξ(]0,k[ᴺ)]` of the ergodic case. -/
noncomputable def WhomErg (p : ℝ≥0∞) (S : DynSystem P N) (H : Ω → Set (Sp N))
    (V : Ω → Sp N → Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ :=
  ⨅ k : ℕ, (∫ ω, SxiR p V (E S.toZAction H) ξ (cubeK ((k : ℝ) + 1)) ω ∂P) / ((k : ℝ) + 1) ^ N

/-- **Theorems 3.16 and 3.19, ergodic case**: if the dynamical system is ergodic, then for a.e.
`ω`, **every** `ξ` and every `x ∈ O`, `W_lim(ω,x,ξ) = W_hom(ξ)` (deterministic). -/
theorem homog_limit_ergodic [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) (hErg : S.IsErgodic) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, V ω (x + zcast z) ξ = V (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ V ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, V ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p V (E S.toZAction H) ξ A) P) :
    ∀ᵐ ω ∂P, ∀ ξ, ∀ x ∈ O,
      HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (WhomErg (P := P) p S H V ξ) := by
  obtain ⟨-, hval⟩ := homog_limit hAK hp hOo hOb S hHY V hα hβ hL hI0 hI1 hI2 hI3 hSm
  have hcont := homog_limit_continuous hAK hp hOo hOb S hHY V hα hβ hL hI0 hI1 hI2 hI3 hSm
  -- for each `ξ`, a.e. `ω`: `W_lim(ω,x,ξ) = W_hom(ξ)`
  have hξ : ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (WhomErg (P := P) p S H V ξ) := fun ξ => by
    filter_upwards [hval ξ, Whom_ae_eq_of_ergodic S hErg H V ξ] with ω h1 h2 x hx
    rw [h1 x hx, h2]; rfl
  set d := TopologicalSpace.denseSeq (Mat m N)
  have hD : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ O,
      HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x (d n) =
        ENNReal.ofReal (WhomErg (P := P) p S H V (d n)) := ae_all_iff.2 fun n => hξ (d n)
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  filter_upwards [hD, hcont] with ω hDω hcω ξ x hx
  -- a second sample `ω'` at which the equality holds for `ξ`
  obtain ⟨ω', ⟨hω'D, hω'c⟩, hω'ξ⟩ := ((hD.and hcont).and (hξ ξ)).exists
  have heq : (fun ζ => HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ζ) =
      fun ζ => HupperLim p (Wscaled V ω') (Oeps O S.toZAction H ω') x ζ := by
    refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq (Mat m N)) (hcω x hx)
      (hω'c x hx) ?_
    rintro _ ⟨n, rfl⟩
    exact (hDω n x hx).trans (hω'D n x hx).symm
  exact (congrFun heq ξ).trans (hω'ξ x hx)

end StochHomog
