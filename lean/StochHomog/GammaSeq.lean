import StochHomog.StrongConnectedness

/-!
# The `Γ(Lᵖ(O_ε,O))-liminf` inequality along sequences

The `Γ(Lᵖ(O_ε,O))`-lower limit of Definition 2.9 is defined with families `{u_ε}_{ε>0}`. The proofs
of the paper (for instance that of Proposition 2.11) also use it along sequences `εₙ → 0`, after the
extraction of a subsequence. This file proves that the liminf inequality holds along any sequence:
a sequence `uₙ ∈ W^{1,p}(O_{εₙ})` is completed into a family by `u_ε = u|_{O_ε}` for `ε ∉ {εₙ}`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ} {p : ℝ≥0∞}

/-- Transport of an element of `W^{1,p}(S)` along an equality `S = S'`. -/
def W1p.transport {S S' : Set (Sp N)} (h : S = S') (w : W1p N m p S) : W1p N m p S' := h ▸ w

@[simp] theorem W1p.transport_toFun {S S' : Set (Sp N)} (h : S = S') (w : W1p N m p S) :
    (W1p.transport h w).toFun = w.toFun := by
  subst h; rfl

/-- **Sequential `Γ-liminf` inequality.** If `I_ε` `Γ(Lᵖ(O_ε,O))`-converges to `I_lim` (in fact,
only `I_lim ≤ Γ-liminf I_ε` is used), `εₙ → 0` is strictly decreasing and positive, and
`uₙ ∈ W^{1,p}(O_{εₙ})` satisfies `‖uₙ - u‖_{Lᵖ(O_{εₙ})} → 0`, then
`I_lim(u) ≤ liminf I_{εₙ}(uₙ)`. -/
theorem le_liminf_of_seq {O : Set (Sp N)} {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞)
    (hI : ∀ u, Ilim u ≤ GammaLiminfOe I u)
    (ε : ℕ → ℝ) (hεa : StrictAnti ε) (hεpos : ∀ n, 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) (u : ∀ n, W1p N m p (Oe (ε n))) (ū : W1p N m p O)
    (hu : Tendsto (fun n => eLpNorm ((u n).toFun - ū.toFun) p (volume.restrict (Oe (ε n))))
      atTop (𝓝 0)) :
    Ilim ū ≤ liminf (fun n => I (ε n) (u n)) atTop := by
  classical
  have hεinj : Function.Injective ε := hεa.injective
  -- the family `v_ε`
  let v : ∀ e, W1p N m p (Oe e) := fun e =>
    if h : ∃ n, ε n = e then W1p.transport (congrArg Oe h.choose_spec) (u h.choose)
    else ū.restrict (hsub e)
  have htr : ∀ n k (hk : ε k = ε n), W1p.transport (congrArg Oe hk) (u k) = u n := by
    intro n k hk
    obtain rfl : k = n := hεinj hk
    rfl
  have hv_eq : ∀ n, v (ε n) = u n := by
    intro n
    have h : ∃ k, ε k = ε n := ⟨n, rfl⟩
    simp only [v, dif_pos h]
    exact htr n _ h.choose_spec
  have hv_toFun : ∀ e, (∃ n, ε n = e) ∨ (v e).toFun = ū.toFun := by
    intro e
    by_cases h : ∃ n, ε n = e
    · exact Or.inl h
    · right; simp only [v, dif_neg h]; rfl
  -- `v_ε → ū` in `Lᵖ(O_ε, O)`
  have hconv : LpConv p Oe (fun e => (v e).toFun) ū.toFun := by
    rw [LpConv, ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_nhds_zero.1 hu η hη).exists_forall_of_atTop
    filter_upwards [Ioo_mem_nhdsGT (hεpos n₀)] with e he
    rcases hv_toFun e with ⟨n, rfl⟩ | h
    · have hn : n₀ ≤ n := by
        by_contra hlt
        exact absurd he.2 (not_lt.2 (hεa (not_le.1 hlt)).le)
      rw [hv_eq n]
      exact hn₀ n hn
    · simp [h]
  calc Ilim ū ≤ GammaLiminfOe I ū := hI ū
    _ ≤ liminf (fun e => I e (v e)) (𝓝[>] 0) := iInf₂_le v hconv
    _ ≤ liminf (fun n => I (ε n) (v (ε n))) atTop := by
        have hmap : Tendsto ε atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hεpos⟩
        exact hmap.liminf_le_liminf_comp
    _ = liminf (fun n => I (ε n) (u n)) atTop := by simp only [hv_eq]

end StochHomog
