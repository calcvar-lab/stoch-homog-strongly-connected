import StochHomog.RelaxLower
import Homogenization.LowerBound

/-!
# Remarks 3.6, 3.7, 3.18 and 4.1

* **Remark 3.6** (the class `Λ`, Definition 3.5):
  (i) a continuous `λ ∈ L^∞(ℝᴺ;[0,∞[)` belongs to `Λ` (`remark36_i`);
  (ii) **corrected form**: if the closure of the set `𝒩` of discontinuity points of `λ` is
  Lebesgue-null, then `λ ∈ Λ` (`remark36_ii`), as in the corrected paper. The previous version took `K_δ = Ū ∖ V_δ` with
  `V_δ = {x ∈ U : dist(x,𝒩) < δ}`; this fails in general, because `K_δ` contains the points of
  `∂U ∩ 𝒩`, at which `λ|_{K_δ}` need not be continuous (example: `λ = 𝟙_{x₁>0}` and `U` a ball
  centred at `0`), and because `lim_{δ→0} 𝓛ᴺ(V_δ) = 0` does not give `𝓛ᴺ(Ū ∖ K_δ) < δ` for the
  same `δ`. Here `V_t = {x ∈ ℝᴺ : dist(x,𝒩) < t}` and the level `t` is chosen with
  `𝓛ᴺ(Ū ∩ V_t) < δ` and `𝓛ᴺ(Ū ∩ {dist(·,𝒩) = t}) = 0` (only countably many levels have
  positive measure), so that no hypothesis on `∂V_t` is needed;
  (iii) `λ ∈ Λ` is continuous a.e.: `ae_continuousAt_of_inClassLambda` (`RelaxLower.lean`).
* **Remark 3.7** (consequences of (C₆)), for a fixed integrand `L` and `λ` with
  `L(x₁,ξ) ≤ |λ(x₁)-λ(x₂)|(1+L(x₂,ξ)) + L(x₂,ξ)`:
  (i) the effective domains of `L(x,·)` do not depend on `x` (`remark37_i`);
  (ii) if `λ|_K` is continuous, so is `L(·,ξ)|_K` (`remark37_ii`, and `remark37_ii_at` at a point);
  (iii) `𝒵L` satisfies the same inequality (`remark37_iii`), hence (i)–(ii) for `𝒵L`;
  (iv) if `λ ∈ Λ`, `L(·,ξ)` and `𝒵L(·,ξ)` are continuous a.e. (`remark37_iv`).
  `remark37` applies this to `W_ε(ω,·,·)` under (C₆).
* **Remark 3.18**: the same for `W(ω,·,·)` under (I₄) (`remark318`).
* **Remark 4.1**, **corrected form** (as in the corrected paper): the previous statement (for a.e. `x`,
  `μ(Q_ρ(x)) = μᵃ(Q_ρ(x))` for small `ρ`) is false in general: for
  `μ = μˢ = Σₙ 2⁻ⁿ δ_{qₙ}` (`qₙ` dense in `O`), `spt(μˢ) = Ō` and `μ(Q_ρ(x)) > 0 = μᵃ(Q_ρ(x))` for
  every `x` and `ρ`. What the proof of Proposition 3.1 uses, (4.12), is true:
  `μˢ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) → 0` for a.e. `x` (`remark41`), hence
  `lim μ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) = lim μᵃ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) = f(x)` a.e. (`remark41_density`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Remark 3.6 -/

/-- **Remark 3.6 (i)**: a continuous bounded nonnegative `λ` belongs to `Λ` (`K_δ = Ū`). -/
theorem remark36_i {lam : Sp N → ℝ} (hb : MemLp lam ⊤ volume) (h0 : ∀ x, 0 ≤ lam x)
    (hc : Continuous lam) : InClassLambda lam := by
  refine ⟨hb, h0, 1, one_pos, fun U _ hUb hUf δ hδ => ⟨closure U, hUb.isCompact_closure,
    subset_rfl, ?_, ?_, hc.continuousOn⟩⟩
  · exact measure_mono_null frontier_closure_subset hUf
  · simpa using hδ.1

/-- **Remark 3.6 (ii)**, corrected form: if the closure of the set of discontinuity points of `λ`
is Lebesgue-null, then `λ ∈ Λ`. -/
theorem remark36_ii {lam : Sp N → ℝ} (hb : MemLp lam ⊤ volume) (h0 : ∀ x, 0 ≤ lam x)
    (hN : volume (closure {x | ¬ ContinuousAt lam x}) = 0) : InClassLambda lam := by
  set 𝒩 := {x | ¬ ContinuousAt lam x}
  rcases 𝒩.eq_empty_or_nonempty with hE | hne
  · refine remark36_i hb h0 (continuous_iff_continuousAt.2 fun x => ?_)
    by_contra hx
    exact (hE ▸ (show x ∈ 𝒩 from hx) : x ∈ (∅ : Set (Sp N)))
  refine ⟨hb, h0, 1, one_pos, fun U _ hUb hUf δ hδ => ?_⟩
  set d : Sp N → ℝ := fun x => infDist x 𝒩
  have hdc : Continuous d := continuous_infDist_pt _
  set C := closure U
  have hCf : volume C ≠ ⊤ := hUb.isCompact_closure.measure_lt_top.ne
  -- `𝓛ᴺ(C ∩ {d < t}) → 𝓛ᴺ(C ∩ closure 𝒩) = 0` as `t ↓ 0`
  have hlim : Tendsto (fun n : ℕ => volume (C ∩ {x | d x < 1 / ((n : ℝ) + 1)})) atTop
      (𝓝 (volume (⋂ n : ℕ, C ∩ {x | d x < 1 / ((n : ℝ) + 1)}))) := by
    refine tendsto_measure_iInter_atTop (fun n => ?_) (fun i j hij => ?_) ⟨0, ?_⟩
    · exact (isClosed_closure.measurableSet.inter
        (measurableSet_lt hdc.measurable measurable_const)).nullMeasurableSet
    · refine inter_subset_inter_right _ fun x hx => ?_
      simp only [mem_ofPred_eq] at hx ⊢
      exact lt_of_lt_of_le hx (by gcongr)
    · exact ne_top_of_le_ne_top hCf (measure_mono inter_subset_left)
  have hI : (⋂ n : ℕ, C ∩ {x | d x < 1 / ((n : ℝ) + 1)}) ⊆ closure 𝒩 := by
    intro x hx
    rw [mem_closure_iff_infDist_zero hne]
    refine le_antisymm ?_ infDist_nonneg
    refine le_of_forall_pos_lt_add fun e he => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    have := (mem_iInter.1 hx n).2
    simp only [mem_ofPred_eq] at this
    change d x < 0 + e
    linarith
  have hI0 : volume (⋂ n : ℕ, C ∩ {x | d x < 1 / ((n : ℝ) + 1)}) = 0 :=
    measure_mono_null hI hN
  rw [hI0] at hlim
  obtain ⟨n, hn⟩ := ((hlim.eventually (gt_mem_nhds (by simpa using hδ.1 :
    (0 : ℝ≥0∞) < ENNReal.ofReal δ))).exists)
  set t₀ : ℝ := 1 / ((n : ℝ) + 1)
  have ht₀ : 0 < t₀ := by positivity
  -- a level `t ∈ ]0,t₀[` with `𝓛ᴺ(C ∩ {d = t}) = 0`
  have hcount : Set.Countable {t : ℝ | 0 < (volume.restrict C) {x | d x = t}} :=
    Measure.countable_meas_level_set_pos hdc.measurable
  obtain ⟨t, ⟨ht0, htt₀⟩, htC⟩ : ∃ t ∈ Ioo 0 t₀, t ∉ {t : ℝ | 0 < (volume.restrict C) {x | d x = t}} := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo 0 t₀ ⊆ {t : ℝ | 0 < (volume.restrict C) {x | d x = t}} := hcon
    have := measure_mono_null hsub (hcount.measure_zero volume)
    rw [Real.volume_Ioo] at this
    simp at this
    linarith
  simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at htC
  rw [Measure.restrict_apply' isClosed_closure.measurableSet] at htC
  refine ⟨C ∩ {x | t ≤ d x}, hUb.isCompact_closure.inter_right (isClosed_le continuous_const hdc),
    inter_subset_left, ?_, ?_, ?_⟩
  · -- frontier
    refine measure_mono_null ((frontier_inter_subset _ _).trans (union_subset_union
      inter_subset_left (inter_subset_inter_right _ (frontier_le_subset_eq continuous_const hdc))))
      ?_
    refine measure_union_null (measure_mono_null frontier_closure_subset hUf) ?_
    have hsub : closure C ∩ {b | t = d b} ⊆ {x | d x = t} ∩ C := by
      rintro x ⟨hx1, hx2⟩
      exact ⟨(show t = d x from hx2).symm, by simpa [C, closure_closure] using hx1⟩
    exact measure_mono_null hsub htC
  · -- measure of the complement
    have hsub : C \ (C ∩ {x | t ≤ d x}) ⊆ C ∩ {x | d x < t₀} := by
      rintro x ⟨hxC, hx⟩
      refine ⟨hxC, ?_⟩
      have : ¬ t ≤ d x := fun h => hx ⟨hxC, h⟩
      simp only [mem_ofPred_eq]; linarith [not_le.1 this]
    exact lt_of_le_of_lt (measure_mono hsub) hn
  · -- continuity
    intro x hx
    have hx𝒩 : x ∉ 𝒩 := fun h => by
      have := hx.2; simp only [mem_ofPred_eq] at this
      rw [show d x = 0 from infDist_zero_of_mem h] at this; linarith
    exact (not_not.1 hx𝒩).continuousWithinAt

/-! ### Remark 3.7 (deterministic form) -/

section Remark37

variable {L : Sp N → Mat m N → ℝ≥0∞} {lam : Sp N → ℝ}

/-- **Remark 3.7 (i)**: the effective domain of `L(x,·)` does not depend on `x`. -/
theorem remark37_i (h : LambdaContinuity L lam) (x₁ x₂ : Sp N) (ξ : Mat m N) :
    L x₁ ξ < ⊤ ↔ L x₂ ξ < ⊤ := by
  have key : ∀ a b, L b ξ < ⊤ → L a ξ < ⊤ := fun a b hb => by
    refine lt_of_le_of_lt (h a b ξ) ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hb⟩), hb⟩
  exact ⟨key x₂ x₁, key x₁ x₂⟩

/-- The two-sided estimate behind Remark 3.7 (ii): with `t = |λ(x)-λ(y)|` and finite values,
`|L(y,ξ) - L(x,ξ)| ≤ t(1+t)(1+L(x,ξ))`. -/
theorem abs_toReal_sub_le (h : LambdaContinuity L lam) (x y : Sp N) (ξ : Mat m N)
    (hx : L x ξ ≠ ⊤) :
    |(L y ξ).toReal - (L x ξ).toReal| ≤
      |lam x - lam y| * (1 + |lam x - lam y|) * (1 + (L x ξ).toReal) := by
  have hy : L y ξ ≠ ⊤ := ((remark37_i h y x ξ).2 (lt_top_iff_ne_top.2 hx)).ne
  set a := (L x ξ).toReal
  set b := (L y ξ).toReal
  set t := |lam x - lam y|
  have ht : 0 ≤ t := abs_nonneg _
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hyx : |lam y - lam x| = t := abs_sub_comm _ _
  -- `b ≤ t(1+a) + a` and `a ≤ t(1+b) + b`
  have h1 : b ≤ t * (1 + a) + a := by
    have := h y x ξ
    rw [hyx] at this
    have := ENNReal.toReal_mono (by finiteness) this
    rwa [ENNReal.toReal_add (by finiteness) hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
      ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_one] at this
  have h2 : a ≤ t * (1 + b) + b := by
    have := h x y ξ
    have := ENNReal.toReal_mono (by finiteness) this
    rwa [ENNReal.toReal_add (by finiteness) hy, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
      ENNReal.toReal_add ENNReal.one_ne_top hy, ENNReal.toReal_one] at this
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ht (mul_nonneg ht (add_nonneg zero_le_one ha))]
  · nlinarith [mul_nonneg ht (mul_nonneg ht (add_nonneg zero_le_one ha))]

/-- **Remark 3.7 (ii)**, within a set: if `λ|_K` is continuous at `x ∈ K`, so is `L(·,ξ)|_K`. -/
theorem remark37_ii_within (h : LambdaContinuity L lam) {K : Set (Sp N)} {x : Sp N}
    (hc : ContinuousWithinAt lam K x) (ξ : Mat m N) :
    ContinuousWithinAt (fun y => L y ξ) K x := by
  by_cases hx : L x ξ = ⊤
  · have : ∀ y, L y ξ = ⊤ := fun y => by
      by_contra hy
      exact absurd ((remark37_i h x y ξ).2 (lt_top_iff_ne_top.2 hy)) (by simp [hx])
    simp only [this]; exact continuousWithinAt_const
  have hy : ∀ y, L y ξ ≠ ⊤ := fun y =>
    ((remark37_i h y x ξ).2 (lt_top_iff_ne_top.2 hx)).ne
  have heq : (fun y => L y ξ) = fun y => ENNReal.ofReal (L y ξ).toReal :=
    funext fun y => (ENNReal.ofReal_toReal (hy y)).symm
  rw [heq]
  refine ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt ?_
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro e he
  set a := (L x ξ).toReal
  have hct : Tendsto (fun y => |lam x - lam y| * (1 + |lam x - lam y|) * (1 + a))
      (𝓝[K] x) (𝓝 0) := by
    have h0 : Tendsto (fun y => |lam x - lam y|) (𝓝[K] x) (𝓝 0) := by
      have := (tendsto_const_nhds (x := lam x)).sub hc
      simpa using this.abs
    simpa using (h0.mul (tendsto_const_nhds.add h0)).mul_const (1 + a)
  filter_upwards [hct.eventually (gt_mem_nhds he)] with y hy'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_toReal_sub_le h x y ξ hx) hy'

/-- **Remark 3.7 (ii)**: if `λ|_K` is continuous, so is `L(·,ξ)|_K`. -/
theorem remark37_ii (h : LambdaContinuity L lam) {K : Set (Sp N)} (hc : ContinuousOn lam K)
    (ξ : Mat m N) : ContinuousOn (fun y => L y ξ) K := fun x hx =>
  remark37_ii_within h (hc x hx) ξ

/-- **Remark 3.7 (ii)**, at a point: if `λ` is continuous at `x`, so is `L(·,ξ)`. -/
theorem remark37_ii_at (h : LambdaContinuity L lam) {x : Sp N} (hc : ContinuousAt lam x)
    (ξ : Mat m N) : ContinuousAt (fun y => L y ξ) x := by
  have := remark37_ii_within h (K := univ) (continuousWithinAt_univ _ _ |>.2 hc) ξ
  exact (continuousWithinAt_univ _ _).1 this

/-- **Remark 3.7 (iii)**: `𝒵L` satisfies the inequality of (C₆) with the same `λ`. -/
theorem remark37_iii (hLm : Measurable (uncurry L)) (h : LambdaContinuity L lam) :
    LambdaContinuity (Zenv L) lam := fun x₁ x₂ ξ => by
  refine (Zenv_le_of_lambda hLm h x₁ x₂ ξ).trans (le_of_eq ?_)
  ring

/-- **Remark 3.7 (iv)**: if `λ ∈ Λ`, then `L(·,ξ)` and `𝒵L(·,ξ)` are continuous a.e. -/
theorem remark37_iv (hLm : Measurable (uncurry L)) (h : LambdaContinuity L lam)
    (hlam : InClassLambda lam) (ξ : Mat m N) :
    ∀ᵐ x ∂volume, ContinuousAt (fun y => L y ξ) x ∧ ContinuousAt (fun y => Zenv L y ξ) x := by
  filter_upwards [ae_continuousAt_of_inClassLambda hlam] with x hx
  exact ⟨remark37_ii_at h hx ξ, remark37_ii_at (remark37_iii hLm h) hx ξ⟩

/-- **Remark 3.7** (all four items, deterministic form). -/
theorem remark37_all (hLm : Measurable (uncurry L)) (h : LambdaContinuity L lam) :
    (∀ x₁ x₂ ξ, L x₁ ξ < ⊤ ↔ L x₂ ξ < ⊤) ∧
    (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => L y ξ) K) ∧
    (LambdaContinuity (Zenv L) lam ∧
      (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => Zenv L y ξ) K) ∧
      ∀ x₁ x₂ ξ, Zenv L x₁ ξ < ⊤ ↔ Zenv L x₂ ξ < ⊤) ∧
    (InClassLambda lam → ∀ ξ, ∀ᵐ x ∂volume,
      ContinuousAt (fun y => L y ξ) x ∧ ContinuousAt (fun y => Zenv L y ξ) x) :=
  ⟨remark37_i h, fun _ hc ξ => remark37_ii h hc ξ,
    ⟨remark37_iii hLm h, fun _ hc ξ => remark37_ii (remark37_iii hLm h) hc ξ,
      remark37_i (remark37_iii hLm h)⟩,
    fun hl ξ => remark37_iv hLm h hl ξ⟩

end Remark37

/-- **Remark 3.7** for `W_ε(ω,·,·)` under (C₆) at `ω`. -/
theorem remark37 (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, Measurable (uncurry (W ε)))
    (hC6 : ∀ ε, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ε) lam) (ε : ℝ) :
    ∃ lam, InClassLambda lam ∧
      (∀ x₁ x₂ ξ, W ε x₁ ξ < ⊤ ↔ W ε x₂ ξ < ⊤) ∧
      (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => W ε y ξ) K) ∧
      (LambdaContinuity (Zenv (W ε)) lam ∧
        (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => Zenv (W ε) y ξ) K) ∧
        ∀ x₁ x₂ ξ, Zenv (W ε) x₁ ξ < ⊤ ↔ Zenv (W ε) x₂ ξ < ⊤) ∧
      ∀ ξ, ∀ᵐ x ∂volume,
        ContinuousAt (fun y => W ε y ξ) x ∧ ContinuousAt (fun y => Zenv (W ε) y ξ) x := by
  obtain ⟨lam, hl, h⟩ := hC6 ε
  obtain ⟨h1, h2, h3, h4⟩ := remark37_all (hWm ε) h
  exact ⟨lam, hl, h1, h2, h3, h4 hl⟩

/-- **Remark 3.18**: the same properties for `W(ω,·,·)` under (I₄), for a.e. `ω`. -/
theorem remark318 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    (hI4 : ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ω) lam) :
    ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧
      (∀ x₁ x₂ ξ, W ω x₁ ξ < ⊤ ↔ W ω x₂ ξ < ⊤) ∧
      (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => W ω y ξ) K) ∧
      (LambdaContinuity (Zenv (W ω)) lam ∧
        (∀ K : Set (Sp N), ContinuousOn lam K → ∀ ξ, ContinuousOn (fun y => Zenv (W ω) y ξ) K) ∧
        ∀ x₁ x₂ ξ, Zenv (W ω) x₁ ξ < ⊤ ↔ Zenv (W ω) x₂ ξ < ⊤) ∧
      ∀ ξ, ∀ᵐ x ∂volume,
        ContinuousAt (fun y => W ω y ξ) x ∧ ContinuousAt (fun y => Zenv (W ω) y ξ) x := by
  filter_upwards [hI4] with ω ⟨lam, hl, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := remark37_all (hWm ω) h
  exact ⟨lam, hl, h1, h2, h3, h4 hl⟩

/-! ### Remark 4.1 (corrected form) -/

/-- **Remark 4.1**, corrected form: if `μˢ` is a finite measure singular with respect to `𝓛ᴺ`,
then `μˢ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x)) → 0` for a.e. `x`. -/
theorem remark41 [NeZero N] (μs : Measure (Sp N)) [IsFiniteMeasure μs]
    (hs : μs ⟂ₘ volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ρ : ℝ => μs (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_measure_ratio_cube_rnDeriv (μ := μs),
    Measure.rnDeriv_eq_zero_of_mutuallySingular hs Measure.AbsolutelyContinuous.rfl] with x hx h0
  rwa [h0] at hx

/-- **Remark 4.1**, corrected form, as used in (4.12): for `μ = μᵃ + μˢ` (`μᵃ ≪ 𝓛ᴺ`,
`μˢ ⟂ 𝓛ᴺ`, finite), for a.e. `x`, `μ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x))` and `μᵃ(Q_ρ(x))/𝓛ᴺ(Q_ρ(x))` both tend
to the density `f(x) = (dμᵃ/d𝓛ᴺ)(x)`. -/
theorem remark41_density [NeZero N] (μa μs : Measure (Sp N)) [IsFiniteMeasure μa]
    [IsFiniteMeasure μs] (hs : μs ⟂ₘ volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun ρ : ℝ => μa (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0)
        (𝓝 (μa.rnDeriv volume x)) ∧
      Tendsto (fun ρ : ℝ => (μa + μs) (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0)
        (𝓝 (μa.rnDeriv volume x)) := by
  filter_upwards [ae_tendsto_measure_ratio_cube_rnDeriv (μ := μa), remark41 μs hs] with x ha h0
  refine ⟨ha, ?_⟩
  have := ha.add h0
  rw [add_zero] at this
  refine this.congr fun ρ => ?_
  rw [Measure.add_apply, ENNReal.add_div]

end StochHomog
