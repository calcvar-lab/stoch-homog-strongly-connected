import StochHomog.HomogLipschitz

/-!
# Theorem 3.16, Step 2: passing from rational to arbitrary `ξ`

The density argument at the end of Step 2: if `f` is uniformly `1/(n+1)`-approximated by `g_n`
and `g_n → a_n`, then `(a_n)` converges and `f → lim a_n`. We also prove that, for `x ∈ O` and
`ρ` small, `O_ε(ω) ∩ Q_ρ(x) = εE(ω) ∩ Q_ρ(x)` for `ε` small (Lemma 3.11(d)).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem dist_le_of_approx {F : Filter ℝ} [NeBot F] {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hg : ∀ n, Tendsto (g n) F (𝓝 (a n)))
    (happ : ∀ n, ∀ᶠ ε in F, |f ε - g n ε| ≤ 1 / ((n : ℝ) + 1)) (n k : ℕ) :
    dist (a n) (a k) ≤ 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by
  rw [Real.dist_eq]
  refine le_of_tendsto ((hg n).sub (hg k)).abs ?_
  filter_upwards [happ n, happ k] with ε h1 h2
  calc |g n ε - g k ε| = |(f ε - g k ε) - (f ε - g n ε)| := by ring_nf
    _ ≤ |f ε - g k ε| + |f ε - g n ε| := abs_sub _ _
    _ ≤ _ := by linarith

theorem cauchySeq_of_approx {F : Filter ℝ} [NeBot F] {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hg : ∀ n, Tendsto (g n) F (𝓝 (a n)))
    (happ : ∀ n, ∀ᶠ ε in F, |f ε - g n ε| ≤ 1 / ((n : ℝ) + 1)) : CauchySeq a := by
  rw [Metric.cauchySeq_iff']
  intro e he
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / e)
  refine ⟨K, fun n hn => ?_⟩
  have hd := dist_le_of_approx hg happ n K
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le hK1 (by exact_mod_cast Nat.add_le_add_right hn 1)
  have h2 : 2 / ((K : ℝ) + 1) < e := by
    rw [div_lt_iff₀ hK1]; rw [div_lt_iff₀ he] at hK; linarith
  calc dist (a n) (a K) ≤ 1 / ((n : ℝ) + 1) + 1 / ((K : ℝ) + 1) := hd
    _ ≤ 2 / ((K : ℝ) + 1) := by
        have : 2 / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) := by ring
        linarith
    _ < e := h2

theorem tendsto_of_approx {F : Filter ℝ} [NeBot F] {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    {ℓ : ℝ} (hg : ∀ n, Tendsto (g n) F (𝓝 (a n)))
    (happ : ∀ n, ∀ᶠ ε in F, |f ε - g n ε| ≤ 1 / ((n : ℝ) + 1))
    (ha : Tendsto a atTop (𝓝 ℓ)) : Tendsto f F (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have hd : ∀ n, dist (a n) ℓ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : Tendsto (fun k : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) atTop
        (𝓝 (1 / ((n : ℝ) + 1) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist ha) h1
      (Eventually.of_forall fun k => dist_le_of_approx hg happ n k)
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / e)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hsmall : 1 / ((n : ℝ) + 1) < e / 3 := by
    rw [div_lt_div_iff₀ hn1 (by norm_num), one_mul]
    rw [div_lt_iff₀ he] at hn; linarith
  filter_upwards [happ n, Metric.tendsto_nhds.1 (hg n) (e / 3) (by positivity)] with ε h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := hd n
  rw [Real.dist_eq] at h3
  calc |f ε - ℓ| = |(f ε - g n ε) + (g n ε - a n) + (a n - ℓ)| := by ring_nf
    _ ≤ |f ε - g n ε| + |g n ε - a n| + |a n - ℓ| := abs_add_three _ _ _
    _ < e := by linarith

/-- For `x ∈ O` and `ρ` small, `O_ε(ω) ∩ Q_ρ(x) = εE(ω) ∩ Q_ρ(x)` for `ε` small (Lemma 3.11(d)
with `U = Q_ρ(x)`, as in Step 2 of the proof of Theorem 3.16). -/
theorem eventually_Oeps_inter_cube [NeZero N] {Ω : Type*} {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) (A : ZAction Ω N) (H : Ω → Set (Sp N))
    (hHY : ∀ ω, H ω ⊆ Ycell) (ω : Ω) {x : Sp N} (hx : x ∈ O) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Oeps O A H ω ε ∩ cube ρ x = scaledE A H ω ε ∩ cube ρ x := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo x hx
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  obtain ⟨hρ0, hρr⟩ := hρ
  set K := closure (cube ρ x)
  have hKO : K ⊆ O := by
    refine (closure_minimal (cube_eq_ball hρ0 x ▸ ball_subset_closedBall) isClosed_closedBall).trans
      ?_
    exact (closedBall_subset_ball (by linarith)).trans hrO
  have hKc : IsCompact K := (isBounded_cube ρ x).isCompact_closure
  have hKne : K.Nonempty := ⟨x, subset_closure (cube_eq_ball hρ0 x ▸ mem_ball_self (by linarith))⟩
  obtain ⟨y₀, hy₀K, hmin⟩ := hKc.exists_isMinOn hKne (continuous_distBdry O).continuousOn
  set δ := distBdry O y₀
  have hδ : 0 < δ := distBdry_pos hOo hOb (hKO hy₀K)
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (Real.sqrt N + 1) by positivity)] with ε hε
  obtain ⟨hε0, hεδ⟩ := hε
  refine Oeps_inter_eq hOo A H hHY ω hε0 ((subset_closure).trans hKO) fun y hy => ?_
  have h1 : δ ≤ distBdry O y := hmin (subset_closure hy)
  have h2 : Real.sqrt N * ε < δ := by
    rw [lt_div_iff₀ (by positivity)] at hεδ
    nlinarith
  linarith

end StochHomog
