import StochHomog.Envelope
import Homogenization.Cutoff
import Homogenization.Vitali
import Homogenization.Subadditive

/-!
# Step 2 of the proof of Proposition 3.1: cut-off and slicing method of De Giorgi

For fixed `ε` and `ρ`, with `û = û_ε ∈ W^{1,p}(O;ℝᵐ)`, `S = O_ε(ω)`, `W = W_ε(ω,·,·)` and
`u_{x₀}(x) = a + ξ₀(x - x₀)`, we prove (`slicing`) the inequality obtained in Step 2 from
(4.17)–(4.20):
`𝓗^ρ[W;S](x₀,ξ₀) ≤ (1 + β̃/(ℓα)) ⨍_{Q_ρ(x₀)} W(x,∇û)𝟙_S
   + c₁ ⨍_{Q_ρ(x₀)} ρ^{-p}|û - u_{x₀}|ᵖ + (β̃/ℓ + β(1+|ξ₀|ᵖ))(1-λᴺ)`,
with `β̃ = 3^{p-1}(1+2^{p-1})β(1+|ξ₀|ᵖ)` and a constant `c₁` depending only on `ℓ`, `λ`, `p`, `β`,
`ξ₀` (neither on `ρ` nor on `ε`).

The cut-off functions `φᵢ` are those of the library `Homogenization` (`cutoff`); their gradients
satisfy `‖∇φᵢ‖_∞ ≤ K_{ℓ,λ}/ρ` with a constant `K_{ℓ,λ}` independent of `ρ` (instead of the explicit
`2ℓ/(ρ(1-λ))` of the paper): only this independence is used in the proof.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- The affine function `u_{x₀}(y) = a + ξ₀(y - x₀)`. -/
abbrev affX (a : Tgt m) (ξ₀ : Mat m N) (x₀ : Sp N) : Sp N → Tgt m := affineMap a ξ₀ x₀

/-- The constant `β̃ = 3^{p-1}(1+2^{p-1})β(1+|ξ₀|ᵖ)` of Step 2. -/
noncomputable def betaTilde (p β : ℝ) (ξ₀ : Mat m N) : ℝ :=
  3 ^ (p - 1) * (1 + 2 ^ (p - 1)) * β * (1 + ‖ξ₀‖ ^ p)

theorem betaTilde_nonneg {p β : ℝ} (hβ : 0 ≤ β) (ξ₀ : Mat m N) : 0 ≤ betaTilde p β ξ₀ := by
  unfold betaTilde; positivity

/-- The pointwise bound of Step 2: on the layers, `W(∇ûᵢ) ≤ β̃ (1 + (K/ρ)ᵖ|û - u_{x₀}|ᵖ + |∇û|ᵖ)`,
where `∇ûᵢ = ξ₀ + φᵢ(∇û - ξ₀) + (û - u_{x₀}) ⊗ ∇φᵢ`. -/
theorem enorm_rpow_bound {p : ℝ} (hp : 1 ≤ p) {β : ℝ} (hβ : 0 ≤ β) (ξ₀ G : Mat m N)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (D : Sp N →L[ℝ] ℝ) (w : Tgt m) {K ρ : ℝ} (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hD : ‖D‖ ≤ K / ρ) :
    ENNReal.ofReal β * (1 + ‖ξ₀ + (c • (G - ξ₀) + D.smulRight w)‖ₑ ^ p) ≤
      ENNReal.ofReal (betaTilde p β ξ₀) *
        (1 + ENNReal.ofReal (K ^ p) * (ENNReal.ofReal (ρ⁻¹ ^ p) * ‖w‖ₑ ^ p) + ‖G‖ₑ ^ p) := by
  have hp0 : 0 ≤ p - 1 := by linarith
  set a : ℝ≥0∞ := ‖ξ₀‖ₑ
  set b : ℝ≥0∞ := ‖G‖ₑ
  set d : ℝ≥0∞ := ENNReal.ofReal K * (ENNReal.ofReal ρ⁻¹ * ‖w‖ₑ)
  -- `|ξ₀ + φ(G - ξ₀) + w ⊗ ∇φ| ≤ |ξ₀| + |G| + (K/ρ)|w|`
  have hnorm : ‖ξ₀ + (c • (G - ξ₀) + D.smulRight w)‖ₑ ≤ a + b + d := by
    have h1 : ξ₀ + (c • (G - ξ₀) + D.smulRight w) = (1 - c) • ξ₀ + c • G + D.smulRight w := by
      module
    have hr : ‖ξ₀ + (c • (G - ξ₀) + D.smulRight w)‖ ≤ ‖ξ₀‖ + ‖G‖ + K * (ρ⁻¹ * ‖w‖) := by
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · rw [norm_smul, Real.norm_of_nonneg hc0]
        exact mul_le_of_le_one_left (norm_nonneg _) hc1
      · rw [ContinuousLinearMap.norm_smulRight_apply, ← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ofReal_norm, ofReal_norm,
      ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (inv_nonneg.2 hρ.le), ofReal_norm]
  -- `(a + b + d)ᵖ ≤ 2^{p-1} aᵖ + 4^{p-1}(bᵖ + dᵖ)`
  have hpow : (a + b + d) ^ p ≤ 2 ^ (p - 1) * a ^ p + 2 ^ (p - 1) * 2 ^ (p - 1) * (b ^ p + d ^ p) := by
    calc (a + b + d) ^ p = (a + (b + d)) ^ p := by rw [add_assoc]
      _ ≤ 2 ^ (p - 1) * (a ^ p + (b + d) ^ p) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ ≤ 2 ^ (p - 1) * (a ^ p + 2 ^ (p - 1) * (b ^ p + d ^ p)) := by
          gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = _ := by ring
  have hd : d ^ p = ENNReal.ofReal (K ^ p) * (ENNReal.ofReal (ρ⁻¹ ^ p) * ‖w‖ₑ ^ p) := by
    simp only [d]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.ofReal_rpow_of_nonneg hK (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hρ.le) (by linarith)]
  -- the constants
  set k : ℝ≥0∞ := ENNReal.ofReal (3 ^ (p - 1) * (1 + 2 ^ (p - 1)))
  have h2k : (2 : ℝ≥0∞) ^ (p - 1) ≤ k := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (1 : ℝ) ≤ 3 ^ (p - 1) := Real.one_le_rpow (by norm_num) hp0
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (p - 1)]
  have h4k : (2 : ℝ≥0∞) ^ (p - 1) * 2 ^ (p - 1) ≤ k := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h23 : (2 : ℝ) ^ (p - 1) ≤ 3 ^ (p - 1) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hp0
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (p - 1)]
  have h1k : (1 : ℝ≥0∞) ≤ k := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (1 : ℝ) ≤ 3 ^ (p - 1) := Real.one_le_rpow (by norm_num) hp0
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (p - 1)]
  have hbt : ENNReal.ofReal (betaTilde p β ξ₀) = k * ENNReal.ofReal β * (1 + a ^ p) := by
    unfold betaTilde
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
  rw [hbt, ← hd]
  calc ENNReal.ofReal β * (1 + ‖ξ₀ + (c • (G - ξ₀) + D.smulRight w)‖ₑ ^ p)
      ≤ ENNReal.ofReal β * (1 + (2 ^ (p - 1) * a ^ p + 2 ^ (p - 1) * 2 ^ (p - 1) * (b ^ p + d ^ p))) := by
        gcongr
        exact (ENNReal.rpow_le_rpow hnorm (by linarith)).trans hpow
    _ ≤ ENNReal.ofReal β * (k * (1 + a ^ p) * (1 + d ^ p + b ^ p)) := by
        gcongr
        calc 1 + (2 ^ (p - 1) * a ^ p + 2 ^ (p - 1) * 2 ^ (p - 1) * (b ^ p + d ^ p))
            ≤ k * 1 + (k * a ^ p + k * (b ^ p + d ^ p)) := by
              gcongr; rw [mul_one]; exact h1k
          _ = k * (1 + a ^ p + b ^ p + d ^ p) := by ring
          _ ≤ k * ((1 + a ^ p) * (1 + d ^ p + b ^ p)) := by
              gcongr
              calc 1 + a ^ p + b ^ p + d ^ p = (1 + a ^ p) * 1 + 1 * (d ^ p + b ^ p) := by ring
                _ ≤ (1 + a ^ p) * 1 + (1 + a ^ p) * (d ^ p + b ^ p) := by
                    gcongr; exact le_self_add
                _ = (1 + a ^ p) * (1 + d ^ p + b ^ p) := by ring
          _ = k * (1 + a ^ p) * (1 + d ^ p + b ^ p) := by ring
    _ = k * ENNReal.ofReal β * (1 + a ^ p) * (1 + d ^ p + b ^ p) := by ring

/-- The integrand `β̃ (1 + Kᵖ ρ^{-p}|û - u_{x₀}|ᵖ + |∇û|ᵖ 𝟙_S)` bounding `W(∇ûᵢ)𝟙_S` on the layers. -/
noncomputable def layerBound {p : ℝ≥0∞} {O : Set (Sp N)} (β : ℝ) (ξ₀ : Mat m N) (K ρ : ℝ)
    (S : Set (Sp N)) (û : W1p N m p O) (a : Tgt m) (x₀ : Sp N) (y : Sp N) : ℝ≥0∞ :=
  ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
    (1 + ENNReal.ofReal (K ^ p.toReal) *
        (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
      S.indicator (fun y => ‖û.grad y‖ₑ ^ p.toReal) y)

theorem cube_mono {r ρ : ℝ} (h : r ≤ ρ) (x : Sp N) : cube r x ⊆ cube ρ x := by
  intro y hy
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hy ⊢
  intro i
  obtain ⟨h1, h2⟩ := hy i
  constructor <;> linarith

theorem one_le_toReal_of_fact {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : 1 ≤ p.toReal := by
  have := ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  rwa [ENNReal.toReal_one] at this

/-- **One layer of Step 2.** With the cut-off `φ` between `Q_{sr}(x₀)` and `Q_r(x₀)` (`r ≤ ρ`,
`‖∇φ‖ ≤ K/ρ`), the competitor `ûᵢ = u_{x₀} + φ(û - u_{x₀}) ∈ u_{x₀} + W^{1,p}_0(Q_ρ(x₀);ℝᵐ)` gives
`|Q_ρ| 𝓗^ρ[W;S](x₀,ξ₀) ≤ ∫_{Q_ρ} W(∇û)𝟙_S + ∫_{Q_r ∖ Q_{sr}} β̃(⋯) + β(1+|ξ₀|ᵖ)|Q_ρ ∖ Q_r|`. -/
theorem Hrho_le_layer [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (û : W1p N m p O)
    (S : Set (Sp N)) {W : Sp N → Mat m N → ℝ≥0∞} {β : ℝ} (hβ : 0 ≤ β)
    (hC4 : ∀ x ξ, W x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : Sp N} (hQO : closedBall x₀ (ρ / 2) ⊆ O) (a : Tgt m)
    (ξ₀ : Mat m N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr0 : 0 < r) (hrρ : r ≤ ρ)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (cutoff hs r x₀) y‖ ≤ K / ρ) :
    Hrho p W S ρ x₀ ξ₀ ≤ (volume (cube ρ x₀))⁻¹ *
      ((∫⁻ y in cube ρ x₀, S.indicator (fun y => W y (û.grad y)) y) +
        (∫⁻ y in cube r x₀ \ cube (s * r) x₀, layerBound β ξ₀ K ρ S û a x₀ y) +
        ENNReal.ofReal (β * (1 + ‖ξ₀‖ ^ p.toReal)) * volume (cube ρ x₀ \ cube r x₀)) := by
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hp
  set φ := cutoff hs r x₀ with hφ
  set w₁ : Sp N → Tgt m := fun y => φ y • (û.toFun y - affX a ξ₀ x₀ y)
  set w₂ : Sp N → Mat m N := fun y => φ y • (û.grad y - ξ₀) +
    (fderiv ℝ φ y).smulRight (û.toFun y - affX a ξ₀ x₀ y)
  -- the competitor
  have hw : (w₁, w₂) ∈ (W1p0ae p (cube ρ x₀) : Set ((Sp N → Tgt m) × (Sp N → Mat m N))) := by
    refine W1p0ae_mono (cube_mono hrρ x₀) (W1p0_subset_W1p0ae _ _ ?_)
    obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q := ⟨p.toReal, (ENNReal.ofReal_toReal hp).symm⟩
    exact cutoff_sub_affine_mem_W1p0 hOo hOb û a ξ₀ x₀ hs hr0 x₀
      ((closedBall_subset_closedBall (by linarith)).trans hQO)
  have hH : Hrho p W S ρ x₀ ξ₀ ≤ (volume (cube ρ x₀))⁻¹ *
      ∫⁻ y in cube ρ x₀, S.indicator (fun y => W y (ξ₀ + w₂ y)) y := by
    unfold Hrho
    exact iInf₂_le (w₁, w₂) hw
  set F : Sp N → ℝ≥0∞ := fun y => S.indicator (fun y => W y (ξ₀ + w₂ y)) y with hF
  refine hH.trans (mul_le_mul_right ?_ _)
  -- splitting `Q_ρ = Q_{sr} ∪ (Q_r ∖ Q_{sr}) ∪ (Q_ρ ∖ Q_r)`
  have hcov : cube ρ x₀ ⊆ (cube (s * r) x₀ ∪ (cube r x₀ \ cube (s * r) x₀)) ∪
      (cube ρ x₀ \ cube r x₀) := by
    intro y hy
    by_cases h1 : y ∈ cube (s * r) x₀
    · exact Or.inl (Or.inl h1)
    by_cases h2 : y ∈ cube r x₀
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inr ⟨hy, h2⟩
  have hsplit : ∫⁻ y in cube ρ x₀, F y ≤ (∫⁻ y in cube (s * r) x₀, F y) +
      (∫⁻ y in cube r x₀ \ cube (s * r) x₀, F y) + ∫⁻ y in cube ρ x₀ \ cube r x₀, F y :=
    (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
      (add_le_add (lintegral_union_le _ _ _) le_rfl))
  refine hsplit.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · -- on `Q_{sr}`, `∇ûᵢ = ∇û`
    have hsr : s * r ≤ ρ := (mul_le_of_le_one_left hr0.le hs.2.le).trans hrρ
    refine (setLIntegral_mono' (isOpen_cube _ _).measurableSet fun y hy => ?_).trans
      (lintegral_mono_set (cube_mono hsr x₀))
    have h1 : φ y = 1 := cutoff_eq_one hs hr0 x₀ hy
    have h0 : fderiv ℝ φ y = 0 := fderiv_cutoff_eq_zero hs hr0 x₀ hy
    have : ξ₀ + w₂ y = û.grad y := by simp only [w₂, h1, h0, one_smul]; simp
    by_cases hyS : y ∈ S
    · simp only [F, indicator_of_mem hyS, this, le_refl]
    · simp only [F, indicator_of_notMem hyS, le_refl]
  · -- on the layer, the pointwise bound
    refine setLIntegral_mono' ((isOpen_cube _ _).measurableSet.diff
      (isOpen_cube _ _).measurableSet) fun y _ => ?_
    simp only [F, layerBound]
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS, indicator_of_mem hyS]
      refine (hC4 y _).trans ?_
      exact enorm_rpow_bound hp1 hβ ξ₀ (û.grad y) (φ y) (cutoff_nonneg hs r x₀ y)
        (cutoff_le_one hs r x₀ y) (fderiv ℝ φ y) _ hK0 hρ (hK y)
    · rw [indicator_of_notMem hyS]; exact zero_le
  · -- off `Q̄_r`, `∇ûᵢ = ξ₀` (the sphere `∂Q_r` is negligible)
    have hsph : volume (sphere x₀ (r / 2)) = 0 := Measure.addHaar_sphere volume x₀ (r / 2)
    have hae : ∀ᵐ y ∂(volume.restrict (cube ρ x₀ \ cube r x₀)),
        F y ≤ ENNReal.ofReal (β * (1 + ‖ξ₀‖ ^ p.toReal)) := by
      rw [ae_restrict_iff' ((isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet)]
      have hns : ∀ᵐ y ∂volume, y ∉ sphere x₀ (r / 2) := measure_eq_zero_iff_ae_notMem.1 hsph
      filter_upwards [hns] with y hys hy
      have hyc : y ∉ closedBall x₀ (r / 2) := by
        intro hc
        rcases (le_iff_lt_or_eq.1 (mem_closedBall.1 hc)) with hlt | heq
        · exact hy.2 (by rw [cube_eq_ball hr0]; exact hlt)
        · exact hys heq
      have hts : y ∉ tsupport φ := fun h => hyc (tsupport_cutoff_subset hs hr0 x₀ h)
      have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hts
      have hd0 : fderiv ℝ φ y = 0 := by
        by_contra h
        exact hts (support_fderiv_subset ℝ (by simpa [Function.mem_support] using h))
      have : ξ₀ + w₂ y = ξ₀ := by simp only [w₂, h0, hd0, zero_smul]; simp
      refine (indicator_le_self _ _ y).trans ?_
      change W y (ξ₀ + w₂ y) ≤ _
      rw [this]
      refine (hC4 y ξ₀).trans_eq ?_
      rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [setLIntegral_const]

/-- The radii `rⱼ = (λ + j(1-λ)/ℓ)ρ` of the cubes `𝒬ⱼ` (`r₀ = λρ`, `r_ℓ = ρ`). -/
noncomputable def rad (t : ℝ) (ℓ : ℕ) (ρ : ℝ) (j : ℕ) : ℝ := (t + j * ((1 - t) / ℓ)) * ρ

/-- The ratio `s_j = r_j / r_{j+1}`. -/
noncomputable def ratio (t : ℝ) (ℓ : ℕ) (j : ℕ) : ℝ := (t + j * ((1 - t) / ℓ)) / (t + (j + 1) * ((1 - t) / ℓ))

theorem ratio_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℕ) :
    ratio t ℓ j ∈ Ioo (0 : ℝ) 1 := by
  have hδ : 0 < (1 - t) / ℓ := div_pos (by linarith [ht.2]) (by exact_mod_cast hℓ)
  have h1 : 0 < t + j * ((1 - t) / ℓ) := by have := ht.1; positivity
  unfold ratio
  constructor
  · exact div_pos h1 (by linarith)
  · rw [div_lt_one (by linarith)]; push_cast; linarith

theorem ratio_mul_rad {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ρ : ℝ) (j : ℕ) :
    ratio t ℓ j * rad t ℓ ρ (j + 1) = rad t ℓ ρ j := by
  have hδ : 0 < (1 - t) / ℓ := div_pos (by linarith [ht.2]) (by exact_mod_cast hℓ)
  have h1 : 0 < t + j * ((1 - t) / ℓ) := by have := ht.1; positivity
  have hb : t + ((j : ℝ) + 1) * ((1 - t) / ℓ) ≠ 0 := by have := ht.1; positivity
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hb' : t * ℓ + (1 - t) * (j + 1) ≠ 0 := by
    have : 0 ≤ (1 - t) * ((j : ℝ) + 1) := mul_nonneg (by linarith [ht.2]) (by positivity)
    have : 0 < t * ℓ := mul_pos ht.1 hℓ'
    linarith
  unfold ratio rad
  push_cast
  field_simp

theorem rad_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : ℝ} (hρ : 0 < ρ)
    (j : ℕ) : 0 < rad t ℓ ρ j := by
  have hδ : 0 < (1 - t) / ℓ := div_pos (by linarith [ht.2]) (by exact_mod_cast hℓ)
  unfold rad; have := ht.1; positivity

theorem rad_mono {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : ℝ} (hρ : 0 < ρ)
    {i j : ℕ} (hij : i ≤ j) : rad t ℓ ρ i ≤ rad t ℓ ρ j := by
  have hδ : 0 < (1 - t) / ℓ := div_pos (by linarith [ht.2]) (by exact_mod_cast hℓ)
  unfold rad
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  gcongr

theorem rad_zero (t : ℝ) (ℓ : ℕ) (ρ : ℝ) : rad t ℓ ρ 0 = t * ρ := by simp [rad]

theorem rad_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ρ : ℝ} (hρ : 0 < ρ)
    {j : ℕ} (hj : j ≤ ℓ) : rad t ℓ ρ j ≤ ρ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  unfold rad
  have : (j : ℝ) ≤ ℓ := by exact_mod_cast hj
  have hδ : 0 ≤ (1 - t) / ℓ := div_nonneg (by linarith [ht.2]) hℓ'.le
  have h : t + j * ((1 - t) / ℓ) ≤ 1 := by
    calc t + j * ((1 - t) / ℓ) ≤ t + ℓ * ((1 - t) / ℓ) := by
          have := mul_le_mul_of_nonneg_right this hδ; linarith
      _ = 1 := by field_simp; ring
  nlinarith

/-- **Step 2 of the proof of Proposition 3.1** (cut-off and slicing method of De Giorgi): for
`ℓ ≥ 1` and `λ ∈ ]0,1[` there is a constant `K_{ℓ,λ}` (bounding `ρ‖∇φᵢ‖_∞`) such that, for all
`ρ`, `x₀`, `S = O_ε`, `W = W_ε` satisfying (C₃)–(C₄), `û = û_ε` and `u_{x₀}(x) = a + ξ₀(x - x₀)`,
`𝓗^ρ[W;S](x₀,ξ₀) ≤ A + (β̃/ℓ)(A/α + K_{ℓ,λ}ᵖ E + (1-λᴺ)) + β(1+|ξ₀|ᵖ)(1-λᴺ)`
with `A = ⨍_{Q_ρ(x₀)} W(x,∇û)𝟙_S` and `E = ⨍_{Q_ρ(x₀)} ρ^{-p}|û - u_{x₀}|ᵖ`
(this is (4.18) combined with (4.19)–(4.20), i.e. the inequality preceding the passage to the limit `ε → 0`). -/
theorem slicing [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (O : Set (Sp N)), IsOpen O → Bornology.IsBounded O →
      ∀ (û : W1p N m p O) (S : Set (Sp N)) (W : Sp N → Mat m N → ℝ≥0∞),
      (∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W x ξ) →
      (∀ x ξ, W x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) →
      ∀ (ρ : ℝ), 0 < ρ → ∀ (x₀ : Sp N), closedBall x₀ (ρ / 2) ⊆ O → ∀ (a : Tgt m) (ξ₀ : Mat m N),
      Hrho p W S ρ x₀ ξ₀ ≤
        (volume (cube ρ x₀))⁻¹ * (∫⁻ y in cube ρ x₀, S.indicator (fun y => W y (û.grad y)) y) +
        (ℓ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
          (ENNReal.ofReal α⁻¹ *
              ((volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀, S.indicator (fun y => W y (û.grad y)) y) +
            ENNReal.ofReal (K ^ p.toReal) * ((volume (cube ρ x₀))⁻¹ *
              ∫⁻ y in cube ρ x₀, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) *
                ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
            ENNReal.ofReal (1 - t ^ N)) +
        ENNReal.ofReal (β * (1 + ‖ξ₀‖ ^ p.toReal)) * ENNReal.ofReal (1 - t ^ N) := by
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hp
  -- the cut-off constants `C_j` for the ratios `s_j`
  have hexC : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (hs : ratio t ℓ j ∈ Ioo (0 : ℝ) 1) (r : ℝ) (x y : Sp N),
      0 < r → ‖fderiv ℝ (cutoff hs r x) y‖ ≤ C / r := by
    intro j
    by_cases hs : ratio t ℓ j ∈ Ioo (0 : ℝ) 1
    · obtain ⟨C, hC0, hC⟩ := exists_cutoff_fderiv_bound (N := N) hs
      exact ⟨C, hC0, fun _ r x y hr => hC r x y hr⟩
    · exact ⟨0, le_rfl, fun h => absurd h hs⟩
  choose C hC0 hC using hexC
  set K : ℝ := (∑ j ∈ Finset.range (ℓ + 1), C j) / t with hK
  have hK0 : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun j _ => hC0 j) ht.1.le
  refine ⟨K, hK0, ?_⟩
  intro O hOo hOb û S W hC3 hC4 ρ hρ x₀ hQO a ξ₀
  set V := volume (cube ρ x₀) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos hρ x₀).ne'
  have hVt : V ≠ ⊤ := volume_cube_ne_top ρ x₀
  set IW := ∫⁻ y in cube ρ x₀, S.indicator (fun y => W y (û.grad y)) y
  set G := layerBound β ξ₀ K ρ S û a x₀
  set cβ := ENNReal.ofReal (β * (1 + ‖ξ₀‖ ^ p.toReal))
  set A₀ := cube ρ x₀ \ cube (t * ρ) x₀
  have hA₀m : MeasurableSet A₀ :=
    (isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet
  -- the layers `𝒬_{j+1} ∖ 𝒬_j`, `j < ℓ`
  set Lay : ℕ → Set (Sp N) := fun j => cube (rad t ℓ ρ (j + 1)) x₀ \ cube (rad t ℓ ρ j) x₀
  have hLaym : ∀ j, MeasurableSet (Lay j) := fun j =>
    (isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet
  have hLaysub : ∀ j ∈ Finset.range ℓ, Lay j ⊆ A₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine sdiff_subset_sdiff (cube_mono (rad_le ht hℓ hρ hj) x₀) (cube_mono ?_ x₀)
    rw [← rad_zero t ℓ ρ]; exact rad_mono ht hℓ hρ (Nat.zero_le _)
  have hLaydisj : (↑(Finset.range ℓ) : Set ℕ).PairwiseDisjoint Lay := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.2 fun y hy hy' => hy'.2 ?_
      exact cube_mono (rad_mono ht hℓ hρ h) x₀ hy.1
    · refine Set.disjoint_left.2 fun y hy hy' => hy.2 ?_
      exact cube_mono (rad_mono ht hℓ hρ h) x₀ hy'.1
  -- (one layer) for every `j < ℓ`
  have hlayer : ∀ j ∈ Finset.range ℓ,
      Hrho p W S ρ x₀ ξ₀ ≤ V⁻¹ * (IW + (∫⁻ y in Lay j, G y) + cβ * volume A₀) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hs := ratio_mem ht hℓ j
    have hr0 := rad_pos ht hℓ hρ (j + 1)
    have hrρ : rad t ℓ ρ (j + 1) ≤ ρ := rad_le ht hℓ hρ hj
    have hKj : ∀ y, ‖fderiv ℝ (cutoff hs (rad t ℓ ρ (j + 1)) x₀) y‖ ≤ K / ρ := by
      intro y
      refine (hC j hs _ x₀ y hr0).trans ?_
      have htr : t * ρ ≤ rad t ℓ ρ (j + 1) := by
        rw [← rad_zero t ℓ ρ]; exact rad_mono ht hℓ hρ (Nat.zero_le _)
      have hCj : C j ≤ ∑ i ∈ Finset.range (ℓ + 1), C i :=
        Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))
      calc C j / rad t ℓ ρ (j + 1) ≤ C j / (t * ρ) :=
            div_le_div_of_nonneg_left (hC0 j) (mul_pos ht.1 hρ) htr
        _ ≤ (∑ i ∈ Finset.range (ℓ + 1), C i) / (t * ρ) :=
            div_le_div_of_nonneg_right hCj (mul_pos ht.1 hρ).le
        _ = K / ρ := by rw [hK, div_div]
    have h := Hrho_le_layer hp hOo hOb û S hβ hC4 hρ hQO a ξ₀ hs hr0 hrρ hK0 hKj
    rw [ratio_mul_rad ht hℓ ρ j] at h
    refine h.trans ?_
    have hmono : volume (cube ρ x₀ \ cube (rad t ℓ ρ (j + 1)) x₀) ≤ volume A₀ := by
      refine measure_mono (sdiff_subset_sdiff_right (cube_mono ?_ x₀))
      rw [← rad_zero t ℓ ρ]; exact rad_mono ht hℓ hρ (Nat.zero_le _)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hmono (by positivity))) (by positivity)
  -- averaging: some layer carries at most `1/ℓ` of `∫_{Q_ρ ∖ Q_{λρ}} G`
  have hℓ0 : (ℓ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hsumLay : ∑ j ∈ Finset.range ℓ, ∫⁻ y in Lay j, G y ≤ ∫⁻ y in A₀, G y := by
    rw [← lintegral_biUnion_finset hLaydisj (fun j _ => hLaym j)]
    exact lintegral_mono_set (iUnion₂_subset hLaysub)
  obtain ⟨j, hj, hjle⟩ : ∃ j ∈ Finset.range ℓ,
      ∫⁻ y in Lay j, G y ≤ (ℓ : ℝ≥0∞)⁻¹ * ∫⁻ y in A₀, G y := by
    by_contra hcon
    push Not at hcon
    have hlt := ENNReal.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ hcon
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hℓ0 (ENNReal.natCast_ne_top ℓ), one_mul] at hlt
    exact absurd (hlt.trans_le hsumLay) (lt_irrefl _)
  -- the integral of `G` on `Q_ρ ∖ Q_{λρ}`
  have hAO : A₀ ⊆ O := fun y hy => hQO (by
    have := hy.1; rw [cube_eq_ball hρ] at this; exact ball_subset_closedBall this)
  have hmeasE : AEMeasurable (fun y => ENNReal.ofReal (K ^ p.toReal) *
      (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal))
      (volume.restrict A₀) := by
    have h1 : AEStronglyMeasurable (fun y => û.toFun y - affX a ξ₀ x₀ y) (volume.restrict A₀) :=
      (û.memLp.1.mono_measure (Measure.restrict_mono hAO le_rfl)).sub
        (lipschitzWith_affineMap a ξ₀ x₀).continuous.aestronglyMeasurable
    exact (h1.enorm.pow_const _).const_mul _ |>.const_mul _
  have hGW : ∀ y, S.indicator (fun y => ‖û.grad y‖ₑ ^ p.toReal) y ≤
      ENNReal.ofReal α⁻¹ * S.indicator (fun y => W y (û.grad y)) y := by
    intro y
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS, indicator_of_mem hyS]
      calc ‖û.grad y‖ₑ ^ p.toReal = ENNReal.ofReal α⁻¹ * (ENNReal.ofReal α * ‖û.grad y‖ₑ ^ p.toReal) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le), inv_mul_cancel₀ hα.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC3 y _) (by positivity)
    · simp [indicator_of_notMem hyS]
  have hGint : ∫⁻ y in A₀, G y ≤ ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
      (volume A₀ + ENNReal.ofReal (K ^ p.toReal) * (∫⁻ y in cube ρ x₀,
          ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
        ENNReal.ofReal α⁻¹ * IW) := by
    simp only [G, layerBound]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm1 : AEMeasurable (fun y => (1 : ℝ≥0∞) + ENNReal.ofReal (K ^ p.toReal) *
        (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal))
        (volume.restrict A₀) := aemeasurable_const.add hmeasE
    rw [lintegral_add_left' hm1, lintegral_add_left' aemeasurable_const,
      setLIntegral_const, one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (lintegral_mono_set sdiff_subset) (by positivity))) ?_
    calc ∫⁻ y in A₀, S.indicator (fun y => ‖û.grad y‖ₑ ^ p.toReal) y
        ≤ ∫⁻ y in A₀, ENNReal.ofReal α⁻¹ * S.indicator (fun y => W y (û.grad y)) y :=
          lintegral_mono fun y => hGW y
      _ = ENNReal.ofReal α⁻¹ * ∫⁻ y in A₀, S.indicator (fun y => W y (û.grad y)) y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal α⁻¹ * IW :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set sdiff_subset) (by positivity)
  -- `|Q_ρ ∖ Q_{λρ}| = |Q_ρ|(1 - λᴺ)`
  have hvolA : volume A₀ = V * ENNReal.ofReal (1 - t ^ N) := by
    rw [SubaddCube.volume_cube_diff hρ (mul_nonneg ht.1.le hρ.le) (mul_le_of_le_one_left hρ.le ht.2.le),
      mul_div_cancel_right₀ _ hρ.ne']
  -- assembling
  refine (hlayer j hj).trans ?_
  set E := ∫⁻ y in cube ρ x₀, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) *
    ‖û.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal
  set bt := ENNReal.ofReal (betaTilde p.toReal β ξ₀)
  set τ := ENNReal.ofReal (1 - t ^ N)
  have hVV : V⁻¹ * V = 1 := ENNReal.inv_mul_cancel hV0 hVt
  calc V⁻¹ * (IW + (∫⁻ y in Lay j, G y) + cβ * volume A₀)
      ≤ V⁻¹ * (IW + (ℓ : ℝ≥0∞)⁻¹ * (bt * (V * τ + ENNReal.ofReal (K ^ p.toReal) * E +
          ENNReal.ofReal α⁻¹ * IW)) + cβ * (V * τ)) := by
        rw [← hvolA]
        gcongr
        exact hjle.trans (mul_le_mul_of_nonneg_left hGint (by positivity))
    _ = V⁻¹ * IW + (ℓ : ℝ≥0∞)⁻¹ * bt * (ENNReal.ofReal α⁻¹ * (V⁻¹ * IW) +
          ENNReal.ofReal (K ^ p.toReal) * (V⁻¹ * E) + (V⁻¹ * V) * τ) + cβ * ((V⁻¹ * V) * τ) := by
        ring
    _ = _ := by rw [hVV, one_mul]

end StochHomog
