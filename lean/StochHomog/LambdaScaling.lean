import StochHomog.Quasiconvex

/-!
# The class `Λ` is invariant under dilations (Step 1 of the proof of Theorem 3.19)

If `λ ∈ Λ` then `λ_ε = λ(·/ε) ∈ Λ`. As in the paper (revised version), the tolerance used for
`ε⁻¹U` is `δ̃ = min(δ/εᴺ, δ₀)`. We prove it for every dilation factor `c` (`c = 0` included).
-/

open MeasureTheory Filter Topology Set Metric Pointwise
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ}

theorem frontier_smul₀' {c : ℝ} (hc : c ≠ 0) (s : Set (Sp N)) :
    frontier (c • s) = c • frontier s := by
  rw [frontier, frontier, closure_smul₀, interior_smul₀ hc, smul_set_sdiff₀ hc]

theorem volume_smul_null {c : ℝ} {s : Set (Sp N)} (hs : volume s = 0) : volume (c • s) = 0 := by
  rw [Measure.addHaar_smul, hs, mul_zero]

/-- **`Λ` is invariant under dilations**: `x ↦ λ(c x)` is in `Λ` if `λ` is. -/
theorem InClassLambda.comp_smul {lam : Sp N → ℝ} (hl : InClassLambda lam) (c : ℝ) :
    InClassLambda (fun x => lam (c • x)) := by
  obtain ⟨hLp, hnn, δ₀, hδ₀, hP⟩ := hl
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul]
    refine ⟨memLp_top_const _, fun _ => hnn 0, 1, one_pos, fun U hUo hUb hU δ hδ => ?_⟩
    refine ⟨closure U, hUb.isCompact_closure, subset_rfl,
      measure_mono_null (frontier_closure_subset) hU, ?_, continuousOn_const⟩
    simp [ENNReal.ofReal_pos.2 hδ.1]
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Sp N)) hc
  refine ⟨?_, fun x => hnn _, δ₀, hδ₀, fun U hUo hUb hU δ hδ => ?_⟩
  · have hb : ∀ᵐ x, ‖lam x‖ₑ ≤ (eLpNorm lam ⊤ volume).toNNReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := lam) (μ := volume)] with x hx
      rw [ENNReal.coe_toNNReal hLp.2.ne, eLpNorm_exponent_top]; exact hx
    exact memLp_top_of_bound_enorm (hLp.1.comp_quasiMeasurePreserving hq) _ (hq.ae hb)
  set k : ℝ := |c ^ N|
  have hk : 0 < k := abs_pos.2 (pow_ne_zero _ hc)
  have hfin : Module.finrank ℝ (Sp N) = N := by simp
  set δ' := min (δ * k) δ₀
  have hδ' : δ' ∈ Ioc (0 : ℝ) δ₀ := ⟨lt_min (mul_pos hδ.1 hk) hδ₀, min_le_right _ _⟩
  obtain ⟨K', hK'c, hK'U, hK'fr, hK'vol, hK'cont⟩ := hP (c • U) (hUo.smul₀ hc) (hUb.smul₀ c)
    (by rw [frontier_smul₀' hc]; exact volume_smul_null hU) δ' hδ'
  refine ⟨c⁻¹ • K', hK'c.smul _, ?_, ?_, ?_, ?_⟩
  · have := smul_set_mono (a := c⁻¹) hK'U
    rwa [closure_smul₀, inv_smul_smul₀ hc] at this
  · rw [frontier_smul₀' (inv_ne_zero hc)]; exact volume_smul_null hK'fr
  · have heq : closure U \ c⁻¹ • K' = c⁻¹ • (closure (c • U) \ K') := by
      rw [smul_set_sdiff₀ (inv_ne_zero hc), closure_smul₀, inv_smul_smul₀ hc]
    rw [heq, Measure.addHaar_smul, hfin]
    have hk' : |(c⁻¹) ^ N| = k⁻¹ := by rw [inv_pow, abs_inv]
    rw [hk']
    calc ENNReal.ofReal k⁻¹ * volume (closure (c • U) \ K')
        < ENNReal.ofReal k⁻¹ * ENNReal.ofReal δ' :=
          ENNReal.mul_lt_mul_right (by simp [hk]) ENNReal.ofReal_ne_top hK'vol
      _ = ENNReal.ofReal (k⁻¹ * δ') := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc k⁻¹ * δ' ≤ k⁻¹ * (δ * k) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = δ := by field_simp
  · refine hK'cont.comp (continuous_const_smul c).continuousOn fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [smul_smul, mul_inv_cancel₀ hc] using hy

end StochHomog
