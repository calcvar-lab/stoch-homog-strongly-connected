import StochHomog.HomogProcess
import Homogenization.UpperBound

/-!
# Theorem 3.16, Step 2: `𝓗^ρ[W_ε;O_ε](ω,x,ζ) = 𝒮^ζ(ε⁻¹Q_ρ(x))(ω)/𝓛ᴺ(ε⁻¹Q_ρ(x))`

Eq. (`ProOF-MainHomogenizatioN-TheoreM1-Equa-H-S`), for `ε` small (when
`O_ε(ω) ∩ Q_ρ(x) = εE(ω) ∩ Q_ρ(x)`, Lemma 3.11(d)).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u}

/-- Dilation of an element of `W^{1,p}_0` (a.e. sense); cf. `W1p0.rescale` of the library. -/
theorem W1p0ae.rescale {p : ℝ≥0∞} {U : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφ : φ ∈ W1p0ae p U) {ε : ℝ} (hε : ε ≠ 0) :
    ((fun z => ε⁻¹ • φ.1 (ε • z)), (fun z => φ.2 (ε • z))) ∈ W1p0ae p ((ε • ·) ⁻¹' U) := by
  obtain ⟨h0, h1, h2, h3⟩ := hφ
  have hmap : Measure.map (fun z : Sp N => ε • z) volume =
      ENNReal.ofReal |(ε ^ N)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul _ hε, finrank_Sp]
  have hcTop : ENNReal.ofReal |(ε ^ N)⁻¹| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfLp : MemLp (fun z => φ.1 (ε • z)) p volume := by
    have h := h1.smul_measure hcTop
    rw [← hmap] at h
    exact h.comp_of_map (measurable_const_smul ε).aemeasurable
  have hgLp : MemLp (fun z => φ.2 (ε • z)) p volume := by
    have h := h2.smul_measure hcTop
    rw [← hmap] at h
    exact h.comp_of_map (measurable_const_smul ε).aemeasurable
  refine ⟨?_, hfLp.const_smul ε⁻¹, hgLp, h3.comp_smul hε⟩
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Sp N)) hε
  filter_upwards [hq.ae h0] with z hz hzU
  rw [hz hzU, smul_zero]

theorem W1p0ae.rescale_back_cube {p : ℝ≥0∞} {ε ρ : ℝ} (hε : 0 < ε) (x : Sp N)
    {ψ : (Sp N → Tgt m) × (Sp N → Mat m N)} (hψ : ψ ∈ W1p0ae p (cube (ρ / ε) (ε⁻¹ • x))) :
    ((fun y => ε • ψ.1 (ε⁻¹ • y)), (fun y => ψ.2 (ε⁻¹ • y))) ∈ W1p0ae p (cube ρ x) := by
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have h := W1p0ae.rescale hψ hεinv.ne'
  rw [preimage_smul_cube hεinv] at h
  have hrad : (ρ / ε) / ε⁻¹ = ρ := by field_simp [hε.ne']
  have hcenter : ε • ε⁻¹ • x = x := smul_inv_smul₀ hε.ne' x
  simpa [hrad, hcenter, inv_inv] using h

theorem volume_cube_scale {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) (hρ : 0 ≤ ρ) (x y : Sp N) :
    volume (cube ρ x) = ENNReal.ofReal (ε ^ N) * volume (cube (ρ / ε) y) := by
  rw [volume_cube, volume_cube, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ hε.ne']

/-- **(`Equa-H-S`)**: if `S ∩ Q_ρ(x) = εE(ω) ∩ Q_ρ(x)`, then
`𝓗^ρ[W(ω,·/ε,·);S](x,ζ) = 𝒮^ζ(ε⁻¹Q_ρ(x))(ω) / 𝓛ᴺ(ε⁻¹Q_ρ(x))`. -/
theorem Hrho_eq_Sxi {p : ℝ≥0∞} (A : ZAction Ω N) (H : Ω → Set (Sp N))
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (ω : Ω) {ε : ℝ} (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Sp N) {Sε : Set (Sp N)} (hS : Sε ∩ cube ρ x = scaledE A H ω ε ∩ cube ρ x)
    (ζ : Mat m N) :
    Hrho p (fun y ξ => W ω (ε⁻¹ • y) ξ) Sε ρ x ζ =
      (volume (cube (ρ / ε) (ε⁻¹ • x)))⁻¹ *
        Sxi p W (E A H) ζ (cube (ρ / ε) (ε⁻¹ • x)) ω := by
  set Q' := cube (ρ / ε) (ε⁻¹ • x)
  set L : Sp N → Mat m N → ℝ≥0∞ := fun y ξ => (E A H ω).indicator (fun y => W ω y ξ) y
  have hvol := volume_cube_scale hε ρ hρ.le x (ε⁻¹ • x)
  have hQ0 : volume (cube ρ x) ≠ 0 := (volume_cube_pos hρ x).ne'
  have hQt : volume (cube ρ x) ≠ ⊤ := volume_cube_ne_top ρ x
  have hc : (volume (cube ρ x))⁻¹ * ENNReal.ofReal (ε ^ N) = (volume Q')⁻¹ := by
    have hεN : ENNReal.ofReal (ε ^ N) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; positivity
    rw [hvol, ENNReal.mul_inv (Or.inl hεN) (Or.inl ENNReal.ofReal_ne_top), mul_comm _ (_)⁻¹,
      mul_assoc, ENNReal.inv_mul_cancel hεN ENNReal.ofReal_ne_top, mul_one]
  -- the energy of a competitor on `Q_ρ(x)`
  have hen : ∀ g : Sp N → Mat m N,
      (volume (cube ρ x))⁻¹ * ∫⁻ y in cube ρ x, Sε.indicator (fun y => W ω (ε⁻¹ • y) (ζ + g y)) y
        = (volume Q')⁻¹ * ∫⁻ y in Q', L y (ζ + g (ε • y)) := by
    intro g
    have h1 : ∫⁻ y in cube ρ x, Sε.indicator (fun y => W ω (ε⁻¹ • y) (ζ + g y)) y =
        ∫⁻ y in cube ρ x, L (ε⁻¹ • y) (ζ + g y) := by
      refine setLIntegral_congr_fun (isOpen_cube ρ x).measurableSet fun y hy => ?_
      have hiff : y ∈ Sε ↔ ε⁻¹ • y ∈ E A H ω := by
        have := congrArg (y ∈ ·) hS
        simp only [mem_inter_iff, hy, and_true, eq_iff_iff] at this
        exact this
      by_cases hyS : y ∈ Sε
      · simp [L, indicator_of_mem hyS, indicator_of_mem (hiff.1 hyS)]
      · simp [L, indicator_of_notMem hyS, indicator_of_notMem (fun h => hyS (hiff.2 h))]
    rw [h1, setLIntegral_rescale_energy L hε x ζ g, ← mul_assoc, hc]
  have hL : ∀ ψ : (Sp N → Tgt m) × (Sp N → Mat m N),
      ∫⁻ y in Q', L y (ζ + ψ.2 y) =
        ∫⁻ y in Q', (E A H ω).indicator (fun y => W ω y (ζ + ψ.2 y)) y := by
    intro ψ
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E A H ω
    · simp [L, indicator_of_mem hy]
    · simp [L, indicator_of_notMem hy]
  have hV0 : (volume Q')⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (volume_cube_ne_top _ _)
  have hVt : (volume Q')⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_pos (div_pos hρ hε) _).ne'
  unfold Hrho Sxi
  rw [ENNReal.mul_iInf_of_ne hV0 hVt]
  apply le_antisymm
  · refine le_iInf fun ψ => ?_
    rw [ENNReal.mul_iInf_of_ne hV0 hVt]
    refine le_iInf fun hψ => ?_
    have hφ := W1p0ae.rescale_back_cube hε x hψ
    refine (iInf₂_le _ hφ).trans (le_of_eq ?_)
    rw [hen, ← hL]
    congr 2; funext y
    simp only [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  · refine le_iInf₂ fun φ hφ => ?_
    have hψ := W1p0ae.rescale hφ hε.ne'
    rw [preimage_smul_cube hε] at hψ
    refine (iInf_le _ _).trans ((ENNReal.mul_iInf_of_ne hV0 hVt) ▸ (iInf_le _ hψ) |>.trans ?_)
    rw [hen, ← hL]

end StochHomog
