import StochHomog.Lemma313
import StochHomog.OepsOpen

/-!
# Theorem 3.16, Step 2: the subadditive process `𝒮^ξ`

`𝒮^ξ(A)(ω) = inf { ∫_A W(ω,y,ξ+∇φ(y)) 𝟙_{E(ω)}(y) dy : φ ∈ W^{1,p}_0(A;ℝᵐ) }`.

It is subadditive, covariant (by (I₀) and Lemma 3.12) and bounded (by (I₂)). Its
`𝓕`-measurability is proved in a footnote of the paper; it is a provisional hypothesis here
(`hSm`), to be formalized at the end (like Proposition A.14).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `𝒮^ξ(A)(ω)` (with values in `[0,∞]`). -/
noncomputable def Sxi (p : ℝ≥0∞) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    (ξ : Mat m N) (A : Set (Sp N)) (ω : Ω) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1p0ae p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
    ∫⁻ y in A, (Ee ω).indicator (fun y => W ω y (ξ + φ.2 y)) y

theorem Sxi_le_integral {p : ℝ≥0∞} (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    (ξ : Mat m N) (A : Set (Sp N)) (ω : Ω) {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφ : φ ∈ W1p0ae p A) :
    Sxi p W Ee ξ A ω ≤ ∫⁻ y in A, (Ee ω).indicator (fun y => W ω y (ξ + φ.2 y)) y :=
  iInf₂_le φ hφ

/-- Boundedness, from (I₂). -/
theorem Sxi_le_growth {p : ℝ≥0∞} (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    {β : ℝ} {ω : Ω} (hI2 : ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (ξ : Mat m N) (A : Set (Sp N)) :
    Sxi p W Ee ξ A ω ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) * volume A := by
  refine (Sxi_le_integral W Ee ξ A ω (zero_mem_W1p0ae p A)).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono fun y => (indicator_le_self _ _ y).trans ?_
  simpa using hI2 y ξ

/-- Subadditivity (for every `ω`). -/
theorem Sxi_subadd {p : ℝ≥0∞} [Fact (1 ≤ p)] (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (Ee : Ω → Set (Sp N)) (ξ : Mat m N) (ω : Ω) {A B C : Set (Sp N)}
    (hAb : Bornology.IsBounded A) (hBo : IsOpen B) (hCo : IsOpen C) (hBA : B ⊆ A) (hCA : C ⊆ A)
    (hBC : Disjoint B C) (hnull : volume (A \ (B ∪ C)) = 0) :
    Sxi p W Ee ξ A ω ≤ Sxi p W Ee ξ B ω + Sxi p W Ee ξ C ω :=
  mloc_subadd (W ω) (Ee ω) (W1p.affine (p := p) (O := A) hAb 0 ξ 0) hBo hCo hBC
    (union_subset hBA hCA) hnull

/-- `W^{1,p}_0` (a.e. sense) is invariant under translations. -/
theorem W1p0ae.comp_add {p : ℝ≥0∞} {U : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφ : φ ∈ W1p0ae p U) (a : Sp N) :
    ((fun y => φ.1 (y + a)), (fun y => φ.2 (y + a))) ∈ W1p0ae p ((fun y => y + a) ⁻¹' U) := by
  obtain ⟨h0, h1, h2, h3⟩ := hφ
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) a
  exact ⟨hmp.quasiMeasurePreserving.ae h0, h1.comp_measurePreserving hmp,
    h2.comp_measurePreserving hmp, h3.comp_add a⟩

theorem setLIntegral_translate (f : Sp N → ℝ≥0∞) (a : Sp N) (B : Set (Sp N)) :
    ∫⁻ x in (fun x => x + a) ⁻¹' B, f (x + a) = ∫⁻ y in B, f y :=
  (measurePreserving_add_right (volume : Measure (Sp N)) a).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding f B

theorem image_add_eq_preimage (A : Set (Sp N)) (a : Sp N) :
    (fun x => x + a) '' A = (fun x => x + -a) ⁻¹' A := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hy; exact ⟨y + -a, hy, by simp⟩

/-- **Covariance**, from (I₀) at `ω` and the stationarity of `E` (Lemma 3.12). -/
theorem Sxi_covariant {p : ℝ≥0∞} (S : DynSystem P N) (H : Ω → Set (Sp N))
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) {ω : Ω} {z : Fin N → ℤ}
    (hI0 : ∀ x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ) (ξ : Mat m N) (A : Set (Sp N)) :
    Sxi p W (E S.toZAction H) ξ ((fun x => x + zcast z) '' A) ω =
      Sxi p W (E S.toZAction H) ξ A (S.T z ω) := by
  set a := zcast (N := N) z
  have hE : ∀ x, x + a ∈ E S.toZAction H ω ↔ x ∈ E S.toZAction H (S.T z ω) := fun x => by
    rw [E_stationary]; rfl
  have hpt : ∀ (g : Sp N → Mat m N) x,
      (E S.toZAction H ω).indicator (fun y => W ω y (ξ + g y)) (x + a) =
        (E S.toZAction H (S.T z ω)).indicator (fun y => W (S.T z ω) y (ξ + g (y + a))) x := by
    intro g x
    by_cases hx : x ∈ E S.toZAction H (S.T z ω)
    · rw [indicator_of_mem ((hE x).2 hx), indicator_of_mem hx, hI0]
    · rw [indicator_of_notMem (fun h => hx ((hE x).1 h)), indicator_of_notMem hx]
  rw [image_add_eq_preimage]
  have hset : (fun x => x + a) ⁻¹' ((fun x => x + -a) ⁻¹' A) = A := by ext x; simp
  apply le_antisymm
  · refine le_iInf₂ fun ψ hψ => ?_
    have hφ := W1p0ae.comp_add hψ (-a)
    refine (Sxi_le_integral W _ ξ _ ω hφ).trans (le_of_eq ?_)
    rw [← setLIntegral_translate _ a ((fun x => x + -a) ⁻¹' A), hset]
    refine lintegral_congr fun x => ?_
    rw [hpt]; simp only [add_neg_cancel_right]
  · refine le_iInf₂ fun φ hφ => ?_
    have hψ := W1p0ae.comp_add hφ a
    rw [hset] at hψ
    refine (Sxi_le_integral W _ ξ _ _ hψ).trans (le_of_eq ?_)
    rw [← setLIntegral_translate _ a ((fun x => x + -a) ⁻¹' A), hset]
    exact lintegral_congr fun x => (hpt φ.2 x).symm

/-- The real-valued process `𝒮^ξ`, as in Definition `Def-Subadditive-Process`. -/
noncomputable def SxiR (p : ℝ≥0∞) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    (ξ : Mat m N) (A : Set (Sp N)) (ω : Ω) : ℝ :=
  (Sxi p W Ee ξ A ω).toReal

theorem growth_const_ne_top {p : ℝ≥0∞} (β : ℝ) (ξ : Mat m N) :
    ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by positivity)
      enorm_ne_top⟩)

theorem Sxi_ne_top {p : ℝ≥0∞} (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    {β : ℝ} {ω : Ω} (hI2 : ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (ξ : Mat m N) {A : Set (Sp N)} (hAb : Bornology.IsBounded A) :
    Sxi p W Ee ξ A ω ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (growth_const_ne_top β ξ) hAb.measure_lt_top.ne)
    (Sxi_le_growth W Ee hI2 ξ A)

/-- **`𝒮^ξ` is a subadditive process** (Step 2 of the proof of Theorem 3.16). -/
theorem isSubadditiveProcess_Sxi {p : ℝ≥0∞} [Fact (1 ≤ p)] [IsProbabilityMeasure P]
    (S : DynSystem P N) (H : Ω → Set (Sp N)) (W : Ω → Sp N → Mat m N → ℝ≥0∞) {β : ℝ}
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (ξ : Mat m N)
    (hSm : ∀ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p W (E S.toZAction H) ξ A) P) :
    IsSubadditiveProcess S (SxiR p W (E S.toZAction H) ξ) := by
  set c := ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) with hc
  have hct : c ≠ ⊤ := growth_const_ne_top β ξ
  have hbd : ∀ ω, (∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) →
      ∀ A, Bornology.IsBounded A → 0 ≤ SxiR p W (E S.toZAction H) ξ A ω ∧
        SxiR p W (E S.toZAction H) ξ A ω ≤ c.toReal * volume.real A := by
    intro ω hω A hAb
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hct hAb.measure_lt_top.ne)
      (Sxi_le_growth W (E S.toZAction H) hω ξ A)
    rwa [ENNReal.toReal_mul] at this
  refine ⟨fun A hAo hAb => ?_, ?_, ?_, ⟨c.toReal + 1, by positivity, ?_⟩⟩
  · refine Integrable.of_bound (hSm A hAo hAb).ennreal_toReal.aestronglyMeasurable
      (c.toReal * volume.real A) ?_
    filter_upwards [hI2] with ω hω
    rw [Real.norm_of_nonneg (hbd ω hω A hAb).1]; exact (hbd ω hω A hAb).2
  · filter_upwards [hI2] with ω hω A B C hAo hAb hBo hCo hBA hCA hBC hnull
    have h := Sxi_subadd (p := p) W (E S.toZAction H) ξ ω hAb hBo hCo hBA hCA hBC hnull
    have hB := Sxi_ne_top W (E S.toZAction H) hω ξ (hAb.subset hBA)
    have hC := Sxi_ne_top W (E S.toZAction H) hω ξ (hAb.subset hCA)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hB, hC⟩) h
    rwa [ENNReal.toReal_add hB hC] at this
  · filter_upwards [hI0] with ω hω A hAo hAb z
    exact congrArg ENNReal.toReal (Sxi_covariant S H W (hω z) ξ A)
  · filter_upwards [hI2] with ω hω A hAo hAb
    exact ⟨(hbd ω hω A hAb).1, (hbd ω hω A hAb).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)⟩

end StochHomog
