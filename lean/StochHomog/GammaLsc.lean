import StochHomog.Relaxation

/-!
# The `Γ(Lᵖ(O_ε,O))`-limsup is lower semicontinuous (remark following Definition 2.9)

`Γ-limsup I_ε(u) ≤ liminf_n Γ-limsup I_ε(u_n)` whenever `u_n → u` in `Lᵖ(O)`
(diagonal argument, with the library lemma `exists_diagonal_nhdsGT`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem GammaLimsupOe_le_liminf {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (u : W1p N m p O) (us : ℕ → W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O)) atTop
      (𝓝 0)) :
    GammaLimsupOe I u ≤ liminf (fun n => GammaLimsupOe I (us n)) atTop := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set L := liminf (fun n => GammaLimsupOe I (us n)) atTop
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  have hLt : L < ⊤ := lt_top_iff_ne_top.2 hL
  set η : ℕ → ℝ≥0∞ := fun k => ((k : ℝ≥0∞) + 1)⁻¹
  have hη0 : ∀ k, 0 < η k := fun k => ENNReal.inv_pos.2 (by simp)
  -- choice of `n_k` and of the families `v^k`
  have hn : ∀ k, ∃ n, GammaLimsupOe I (us n) < L + η k ∧
      eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O) < η k := by
    intro k
    have h1 := frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hL (hη0 k).ne')
    have h2 := hconv.eventually (gt_mem_nhds (hη0 k))
    exact (h1.and_eventually h2).exists
  choose n hn using hn
  have hv : ∀ k, ∃ v : ∀ ε, W1p N m p (Oe ε), LpConv p Oe (fun ε => (v ε).toFun) (us (n k)).toFun ∧
      limsup (fun ε => I ε (v ε)) (𝓝[>] 0) < L + η k := by
    intro k
    obtain ⟨v, hv⟩ := iInf_lt_iff.1 (hn k).1
    obtain ⟨hvc, hvl⟩ := iInf_lt_iff.1 hv
    exact ⟨v, hvc, hvl⟩
  choose v hvc hvl using hv
  -- the diagonal family
  have hP : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), I ε (v k ε) < L + η k ∧
      eLpNorm ((v k ε).toFun - (us (n k)).toFun) p (volume.restrict (Oe ε)) < η k := fun k =>
    (eventually_lt_of_limsup_lt (hvl k)).and ((hvc k).eventually (gt_mem_nhds (hη0 k)))
  obtain ⟨κ, hκ, hev⟩ := exists_diagonal_nhdsGT _ hP
  set w : ∀ ε, W1p N m p (Oe ε) := fun ε => v (κ ε) ε
  have hηlim : Tendsto (fun ε => η (κ ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto η atTop (𝓝 0) := by
      have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      simp [η, Function.comp]
    exact this.comp hκ
  have hw : LpConv p Oe (fun ε => (w ε).toFun) u.toFun := by
    have hsum : Tendsto (fun ε => η (κ ε) + η (κ ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hηlim.add hηlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with ε hε
    have hmono : volume.restrict (Oe ε) ≤ volume.restrict O :=
      Measure.restrict_mono (hsub ε) le_rfl
    calc eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Oe ε))
        = eLpNorm (((v (κ ε) ε).toFun - (us (n (κ ε))).toFun) +
            ((us (n (κ ε))).toFun - u.toFun)) p (volume.restrict (Oe ε)) := by
          congr 1; simp only [w]; abel
      _ ≤ eLpNorm ((v (κ ε) ε).toFun - (us (n (κ ε))).toFun) p (volume.restrict (Oe ε)) +
          eLpNorm ((us (n (κ ε))).toFun - u.toFun) p (volume.restrict (Oe ε)) :=
          eLpNorm_add_le ((v (κ ε) ε).memLp.1.sub
            ((us (n (κ ε))).memLp.1.mono_measure hmono))
            (((us (n (κ ε))).memLp.1.sub u.memLp.1).mono_measure hmono) hp1
      _ ≤ η (κ ε) + η (κ ε) := add_le_add hε.2.le
          ((eLpNorm_mono_measure _ hmono).trans (hn (κ ε)).2.le)
  calc GammaLimsupOe I u ≤ limsup (fun ε => I ε (w ε)) (𝓝[>] 0) := iInf₂_le w hw
    _ ≤ limsup (fun ε => L + η (κ ε)) (𝓝[>] 0) :=
        limsup_le_limsup (hev.mono fun ε h => h.1.le)
    _ = L := by
        have : Tendsto (fun ε => L + η (κ ε)) (𝓝[>] 0) (𝓝 (L + 0)) :=
          tendsto_const_nhds.add hηlim
        rw [add_zero] at this
        exact this.limsup_eq

end StochHomog
