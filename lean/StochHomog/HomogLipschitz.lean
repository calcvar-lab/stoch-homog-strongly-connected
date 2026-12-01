import StochHomog.HomogScaling

/-!
# Theorem 3.16, Step 2: the Lipschitz-type estimate on `𝒮^ξ`

From (I₁)–(I₃): `𝒮^ξ(A)(ω) ≤ 𝒮^ζ(A)(ω) + Λ(ξ,ζ) 𝓛ᴺ(A)` with `Λ(ξ,ζ) → 0` as `ζ → ξ`
(eq. (`EquaTi1-1-2`)). The paper uses Hölder's inequality and a tolerance `η`; we use the
elementary inequality `t^{p-1} ≤ 1 + t^p` and an infimum, which gives the same kind of modulus.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem rpow_sub_one_le_one_add {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    x ^ (q - 1) ≤ 1 + x ^ q := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by linarith : (0 : ℝ) ≤ q - 1)
    linarith [Real.rpow_nonneg hx q]
  · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : q - 1 ≤ q)
    linarith

theorem add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_mul_rpow_add_rpow a.toNNReal b.toNNReal hq)
  simpa [NNReal.coe_rpow, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using h

/-- The modulus `Λ(ξ,ζ)`. -/
noncomputable def lipMod (L α β q : ℝ) (ξ ζ : Mat m N) : ℝ :=
  L * ‖ξ - ζ‖ * (3 + 2 ^ (q - 1) * ‖ξ - ζ‖ ^ q) +
    L * ‖ξ - ζ‖ * (2 ^ (q - 1) + 1) / α * (β * (1 + ‖ζ‖ ^ q))

theorem lipMod_nonneg {L α β q : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 ≤ β) (ξ ζ : Mat m N) :
    0 ≤ lipMod L α β q ξ ζ := by
  unfold lipMod; positivity

theorem tendsto_lipMod {L α β q : ℝ} (hq : 0 < q) (ξ : Mat m N) :
    Tendsto (fun ζ => lipMod L α β q ξ ζ) (𝓝 ξ) (𝓝 0) := by
  have hc : Continuous fun ζ : Mat m N => lipMod L α β q ξ ζ := by
    unfold lipMod
    have h1 : Continuous fun ζ : Mat m N => ‖ξ - ζ‖ := (continuous_const.sub continuous_id).norm
    have h2 : Continuous fun ζ : Mat m N => ‖ξ - ζ‖ ^ q :=
      h1.rpow_const fun _ => Or.inr hq.le
    have h3 : Continuous fun ζ : Mat m N => ‖ζ‖ ^ q :=
      continuous_norm.rpow_const fun _ => Or.inr hq.le
    fun_prop
  have := hc.tendsto ξ
  simpa [lipMod] using this

/-- The pointwise estimate behind (`EquaTi1-1-2`). -/
theorem W_le_lipMod {L α q : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hq : 1 ≤ q)
    {V : Mat m N → ℝ≥0∞}
    (hI1 : ∀ ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ q ≤ V ξ)
    (hI3 : ∀ ξ ζ, V ξ ≤ V ζ + ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (q - 1) + ‖ζ‖ ^ (q - 1))))
    (ξ ζ g : Mat m N) :
    V (ξ + g) ≤ V (ζ + g) + ENNReal.ofReal (L * ‖ξ - ζ‖ * (3 + 2 ^ (q - 1) * ‖ξ - ζ‖ ^ q)) +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (2 ^ (q - 1) + 1) / α) * V (ζ + g) := by
  set s := ‖ξ - ζ‖
  set t := ‖ζ + g‖
  have hs : 0 ≤ s := norm_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  have hdiff : (ξ + g) - (ζ + g) = ξ - ζ := by abel
  have hu : ‖ξ + g‖ ≤ s + t := by
    calc ‖ξ + g‖ = ‖(ξ - ζ) + (ζ + g)‖ := by congr 1; abel
      _ ≤ s + t := norm_add_le _ _
  have hpoint : 1 + ‖ξ + g‖ ^ (q - 1) + t ^ (q - 1) ≤
      3 + 2 ^ (q - 1) * s ^ q + (2 ^ (q - 1) + 1) * t ^ q := by
    have a1 := rpow_sub_one_le_one_add (norm_nonneg (ξ + g)) hq
    have a2 := rpow_sub_one_le_one_add ht hq
    have a3 : ‖ξ + g‖ ^ q ≤ (s + t) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hu (by linarith)
    have a4 := add_rpow_le_two_rpow hs ht hq
    nlinarith
  have h1 := hI3 (ξ + g) (ζ + g)
  rw [hdiff] at h1
  have hαt : ENNReal.ofReal (α * t ^ q) ≤ V (ζ + g) := by
    have := hI1 (ζ + g)
    rwa [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg ht (by linarith),
      ← ENNReal.ofReal_mul hα.le] at this
  have hK0 : 0 ≤ L * s * (3 + 2 ^ (q - 1) * s ^ q) := by positivity
  have hK1 : 0 ≤ L * s * (2 ^ (q - 1) + 1) / α := by positivity
  calc V (ξ + g) ≤ V (ζ + g) + ENNReal.ofReal (L * s * (1 + ‖ξ + g‖ ^ (q - 1) + t ^ (q - 1))) :=
        h1
    _ ≤ V (ζ + g) + ENNReal.ofReal (L * s * (3 + 2 ^ (q - 1) * s ^ q) +
          L * s * (2 ^ (q - 1) + 1) / α * (α * t ^ q)) := by
        gcongr
        rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hα.ne', mul_assoc (L * s),
          ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = V (ζ + g) + ENNReal.ofReal (L * s * (3 + 2 ^ (q - 1) * s ^ q)) +
          ENNReal.ofReal (L * s * (2 ^ (q - 1) + 1) / α) * ENNReal.ofReal (α * t ^ q) := by
        rw [ENNReal.ofReal_add hK0 (by positivity), ENNReal.ofReal_mul hK1, add_assoc]
    _ ≤ _ := by gcongr

theorem growth_const_eq {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (ζ : Mat m N) :
    ENNReal.ofReal β * (1 + ‖ζ‖ₑ ^ q) = ENNReal.ofReal (β * (1 + ‖ζ‖ ^ q)) := by
  rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq, ofReal_norm]

/-- **The estimate (`EquaTi1-1-2`)**: `𝒮^ξ(A)(ω) ≤ 𝒮^ζ(A)(ω) + Λ(ξ,ζ) 𝓛ᴺ(A)`. -/
theorem Sxi_le_lipMod {p : ℝ≥0∞} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 ≤ β)
    (hq : 1 ≤ p.toReal) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N)) {ω : Ω}
    (hI1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (ξ ζ : Mat m N) (A : Set (Sp N)) :
    Sxi p W Ee ξ A ω ≤ Sxi p W Ee ζ A ω +
      ENNReal.ofReal (lipMod L α β p.toReal ξ ζ) * volume A := by
  set q := p.toReal
  set K₀ := ENNReal.ofReal (L * ‖ξ - ζ‖ * (3 + 2 ^ (q - 1) * ‖ξ - ζ‖ ^ q))
  set K₁ := ENNReal.ofReal (L * ‖ξ - ζ‖ * (2 ^ (q - 1) + 1) / α)
  have hK1 : (1 + K₁) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hK1' : (1 + K₁) ≠ 0 := by simp
  -- step 1: each competitor
  have h1 : ∀ φ : (Sp N → Tgt m) × (Sp N → Mat m N),
      ∫⁻ y in A, (Ee ω).indicator (fun y => W ω y (ξ + φ.2 y)) y ≤
        (1 + K₁) * (∫⁻ y in A, (Ee ω).indicator (fun y => W ω y (ζ + φ.2 y)) y) +
          K₀ * volume A := by
    intro φ
    rw [← lintegral_const_mul' _ _ hK1, ← setLIntegral_const,
      ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ee ω
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      have := W_le_lipMod hL hα hq (hI1 y) (hI3 y) ξ ζ (φ.2 y)
      calc W ω y (ξ + φ.2 y) ≤ W ω y (ζ + φ.2 y) + K₀ + K₁ * W ω y (ζ + φ.2 y) := this
        _ = (1 + K₁) * W ω y (ζ + φ.2 y) + K₀ := by ring
    · rw [indicator_of_notMem hy]; exact zero_le
  -- step 2: infimum
  have h2 : Sxi p W Ee ξ A ω ≤ (1 + K₁) * Sxi p W Ee ζ A ω + K₀ * volume A := by
    unfold Sxi
    rw [ENNReal.mul_iInf_of_ne hK1' hK1, ENNReal.iInf_add]
    refine le_iInf fun φ => ?_
    rw [ENNReal.mul_iInf_of_ne hK1' hK1, ENNReal.iInf_add]
    refine le_iInf fun hφ => (iInf₂_le φ hφ).trans (h1 φ)
  -- step 3: the growth bound on `𝒮^ζ`
  have h3 := Sxi_le_growth W Ee hI2 ζ A
  rw [growth_const_eq hβ (by linarith)] at h3
  have hmod : ENNReal.ofReal (lipMod L α β q ξ ζ) = K₀ + K₁ * ENNReal.ofReal (β * (1 + ‖ζ‖ ^ q)) := by
    unfold lipMod
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ L * ‖ξ - ζ‖ * (2 ^ (q - 1) + 1) / α by positivity)]
  calc Sxi p W Ee ξ A ω ≤ (1 + K₁) * Sxi p W Ee ζ A ω + K₀ * volume A := h2
    _ = Sxi p W Ee ζ A ω + K₁ * Sxi p W Ee ζ A ω + K₀ * volume A := by ring
    _ ≤ Sxi p W Ee ζ A ω + K₁ * (ENNReal.ofReal (β * (1 + ‖ζ‖ ^ q)) * volume A) +
          K₀ * volume A := by gcongr
    _ = _ := by rw [hmod]; ring

/-- Real form: `|𝒮^ξ(A)(ω) - 𝒮^ζ(A)(ω)| ≤ max(Λ(ξ,ζ), Λ(ζ,ξ)) 𝓛ᴺ(A)`. -/
theorem abs_SxiR_sub_le {p : ℝ≥0∞} {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hβ : 0 ≤ β)
    (hq : 1 ≤ p.toReal) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N)) {ω : Ω}
    (hI1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (ξ ζ : Mat m N) {A : Set (Sp N)} (hAb : Bornology.IsBounded A) :
    |SxiR p W Ee ξ A ω - SxiR p W Ee ζ A ω| ≤
      max (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ) * volume.real A := by
  have hfin : ∀ ξ, Sxi p W Ee ξ A ω ≠ ⊤ := fun ξ => Sxi_ne_top W Ee hI2 ξ hAb
  have hA : volume A ≠ ⊤ := hAb.measure_lt_top.ne
  have key : ∀ ξ ζ, SxiR p W Ee ξ A ω ≤ SxiR p W Ee ζ A ω +
      lipMod L α β p.toReal ξ ζ * volume.real A := by
    intro ξ ζ
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin ζ,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA⟩)
      (Sxi_le_lipMod hL hα hβ hq W Ee hI1 hI2 hI3 ξ ζ A)
    rwa [ENNReal.toReal_add (hfin ζ) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (lipMod_nonneg hL hα hβ ξ ζ)] at h
  have hV := (measureReal_nonneg : 0 ≤ volume.real A)
  rw [abs_le]
  constructor
  · have := key ζ ξ
    nlinarith [le_max_right (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ)]
  · have := key ξ ζ
    nlinarith [le_max_left (lipMod L α β p.toReal ξ ζ) (lipMod L α β p.toReal ζ ξ)]

end StochHomog
