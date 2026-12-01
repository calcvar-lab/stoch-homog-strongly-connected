import StochHomog.Envelopes.FonsecaA1
import StochHomog.DetFinite
import StochHomog.RelaxRecovery

/-!
# Quasiconvex envelope: Theorems A.3, A.4 and Remark A.5 (Dacorogna)

Reusable statements for an integrand `L₀ : 𝕄 → [0,∞]` (here `L₀ = L(x,·)`), with **no
measurability, no growth and no local boundedness** of `L₀`:

* `IsQuasiconvex f` (quasiconvexity in the sense of Morrey, as in the paper): for every `ξ`,
  every bounded open `D ≠ ∅` with `𝓛ᴺ(∂D) = 0` and every `φ ∈ W^{1,∞}_0(D;ℝᵐ)`,
  `f(ξ) ≤ ⨍_D f(ξ + ∇φ)`;
* `Qenv f` (`𝒬f`): the greatest quasiconvex function `≤ f` (`Qenv_le`, `isQuasiconvex_Qenv`,
  `le_Qenv`);
* `isQuasiconvex_of_aff` (the key step): a finite continuous `f` such that
  `f(ξ)|Q| ≤ ∫_Q f(ξ + ∇ψ)` for `ψ ∈ Aff₀(Q)` on the cubes `Q = Q_ρ(0)` is quasiconvex
  (density of `C¹` functions in `W^{1,∞}_0` with bounded gradients — mollification of a
  contraction, `exists_smooth_approx_W1p0` with the indicator of a ball as convex energy —, density
  of `Aff₀` in `C¹_c` — `exists_Aff0_approx_of_contDiff` —, dominated convergence, then from cubes
  to an arbitrary `D` with `𝓛ᴺ(∂D) = 0`);
* **Theorem A.4** (`theorem_A4`): if `𝒵L(x,·)` is finite, then `𝒬L(x,·) = 𝒵L(x,·)`, and
  `𝒵L(x,·)` is quasiconvex;
* **Remark A.5** (`remark_A5`): if `𝒵̂L(x,·)` is finite, then `𝒬L = 𝒵̂L = 𝒵L` at `x`;
* **Theorem A.3** (`theorem_A3`): if `L(x,·)` is finite, then `𝒬L = 𝒵̂L = 𝒵L` at `x`.

The continuity of `𝒵L(x,·)` and `𝒵̂L(x,·)` comes from their rank-one convexity
(Proposition A.1 (c), Remark A.2): this is why no hypothesis on `L` beyond finiteness is needed.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Quasiconvexity and quasiconvex envelope -/

/-- Quasiconvexity in the sense of Morrey (as defined in the appendix of the paper). -/
def IsQuasiconvex (f : Mat m N → ℝ≥0∞) : Prop :=
  ∀ ξ (D : Set (Sp N)), IsOpen D → Bornology.IsBounded D → D.Nonempty →
    volume (frontier D) = 0 → ∀ φ ∈ (W1inf0 D : Set (Sp N → Tgt m)),
      f ξ ≤ (volume D)⁻¹ * ∫⁻ y in D, f (ξ + fderiv ℝ φ y)

/-- The quasiconvex envelope `𝒬f`: the greatest quasiconvex function `≤ f`. -/
noncomputable def Qenv (f : Mat m N → ℝ≥0∞) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨆ g : {g : Mat m N → ℝ≥0∞ // IsQuasiconvex g ∧ g ≤ f}, g.1 ξ

theorem Qenv_le (f : Mat m N → ℝ≥0∞) : Qenv f ≤ f := fun ξ => iSup_le fun g => g.2.2 ξ

theorem le_Qenv {f g : Mat m N → ℝ≥0∞} (hg : IsQuasiconvex g) (hgf : g ≤ f) : g ≤ Qenv f :=
  fun ξ => le_iSup (fun g : {g : Mat m N → ℝ≥0∞ // IsQuasiconvex g ∧ g ≤ f} => g.1 ξ) ⟨g, hg, hgf⟩

theorem isQuasiconvex_Qenv (f : Mat m N → ℝ≥0∞) : IsQuasiconvex (Qenv f) := by
  intro ξ D hD hDb hDne hDf φ hφ
  refine iSup_le fun g => (g.2.1 ξ D hD hDb hDne hDf φ hφ).trans ?_
  gcongr with y
  exact le_iSup (fun g : {g : Mat m N → ℝ≥0∞ // IsQuasiconvex g ∧ g ≤ f} => g.1 _) g

/-- `f` is quasiconvex iff `𝒬f = f`. -/
theorem isQuasiconvex_iff_Qenv_eq (f : Mat m N → ℝ≥0∞) : IsQuasiconvex f ↔ Qenv f = f :=
  ⟨fun h => le_antisymm (Qenv_le f) (le_Qenv h le_rfl), fun h => h ▸ isQuasiconvex_Qenv f⟩

theorem Ycube_nonempty : (Ycube : Set (Sp N)).Nonempty :=
  ⟨fun _ => 1 / 2, by simp [Ycube, cube, Set.mem_pi]⟩

/-- `𝒬L(x,·) ≤ 𝒵L(x,·)` (always). -/
theorem Qenv_le_Zenv (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) : Qenv (L x) ≤ Zenv L x := by
  intro ξ
  refine le_iInf₂ fun φ hφ => ?_
  have h := isQuasiconvex_Qenv (L x) ξ Ycube (isOpen_cube _ _) (isBounded_cube _ _)
    Ycube_nonempty (volume_frontier_cube _ _) φ hφ
  rw [volume_Ycube, inv_one, one_mul] at h
  exact h.trans (lintegral_mono fun y => Qenv_le (L x) _)

/-! ### Quasiconvexity from the `Aff₀` inequality -/

section Key

variable {f : Mat m N → ℝ≥0∞}

/-- A continuous function is bounded on the closed ball `B(0,r)` (in `[0,∞]`, by a finite bound
if it is finite). -/
theorem exists_bound_closedBall (hfin : ∀ ξ, f ξ ≠ ⊤) (hc : Continuous f) (r : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ ζ, ‖ζ‖ ≤ r → f ζ ≤ B := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, ENNReal.zero_ne_top, fun ζ hζ => absurd (lt_of_le_of_lt (norm_nonneg ζ) (hζ.trans_lt hr)) (lt_irrefl 0)⟩
  obtain ⟨ζ₀, -, hζ₀⟩ := (isCompact_closedBall (0 : Mat m N) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hc.continuousOn
  exact ⟨f ζ₀, hfin ζ₀, fun ζ hζ => hζ₀ (by simpa [mem_closedBall, dist_zero_right] using hζ)⟩

/-- Step 1: from `Aff₀(Q)` to `C¹_c(Q)` test functions (density with uniform convergence of
the gradients, dominated convergence). -/
theorem le_C1_of_aff (hfin : ∀ ξ, f ξ ≠ ⊤) (hc : Continuous f) {Q : Set (Sp N)}
    (hQo : IsOpen Q) (hQb : Bornology.IsBounded Q)
    (haff : ∀ ξ, ∀ ψ ∈ (Aff0 Q : Set (Sp N → Tgt m)), f ξ * volume Q ≤ ∫⁻ y in Q, f (ξ + fderiv ℝ ψ y))
    (ξ : Mat m N) {g : Sp N → Tgt m} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (hgQ : tsupport g ⊆ Q) :
    f ξ * volume Q ≤ ∫⁻ y in Q, f (ξ + fderiv ℝ g y) := by
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose ψ hψ hψu hψg using fun j : ℕ => exists_Aff0_approx_of_contDiff (m := m) hQo hQb hg hgs
    hgQ (hε j)
  obtain ⟨R, hR⟩ := (hg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hgs.fderiv (𝕜 := ℝ))
  obtain ⟨B, hBt, hB⟩ := exists_bound_closedBall hfin hc (‖ξ‖ + R + 1)
  have hall : ∀ᵐ y ∂volume, ∀ j, ‖fderiv ℝ (ψ j) y - fderiv ℝ g y‖ ≤ 1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 hψg
  have hlim : Tendsto (fun j => ∫⁻ y in Q, f (ξ + fderiv ℝ (ψ j) y)) atTop
      (𝓝 (∫⁻ y in Q, f (ξ + fderiv ℝ g y))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => B) (fun j => ?_) (fun j => ?_)
      ?_ ?_
    · exact hc.measurable.comp (measurable_const.add (measurable_fderiv ℝ (ψ j)))
    · filter_upwards [ae_restrict_of_ae hall] with y hy
      refine hB _ ?_
      have h1 := hy j
      have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc ‖ξ + fderiv ℝ (ψ j) y‖ ≤ ‖ξ‖ + ‖fderiv ℝ (ψ j) y‖ := norm_add_le _ _
        _ ≤ ‖ξ‖ + (‖fderiv ℝ g y‖ + 1) := by
            gcongr
            have := norm_le_insert' (fderiv ℝ (ψ j) y) (fderiv ℝ g y)
            linarith
        _ ≤ ‖ξ‖ + R + 1 := by linarith [hR y]
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top hBt hQb.measure_lt_top.ne
    · filter_upwards [ae_restrict_of_ae hall] with y hy
      refine (hc.tendsto _).comp (tendsto_const_nhds.add ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) hy tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' hlim fun j => haff ξ (ψ j) (hψ j)

/-- The convex energy `Ψ_K = 0` on the closed ball `B(0,K)`, `+∞` outside. -/
noncomputable def ballInd (K : ℝ) (η : Mat m N) : ℝ≥0∞ := if ‖η‖ ≤ K then 0 else ⊤

theorem convexENN_ballInd (K : ℝ) : ConvexENN (ballInd (m := m) (N := N) K) := by
  intro ξ ζ t ht
  have ht' : ((1 - t : ℝ≥0) : ℝ) = 1 - t := NNReal.coe_sub ht
  have ht1 : (t : ℝ) ≤ 1 := ht
  by_cases hz : ‖(t : ℝ) • ξ + ((1 - t : ℝ≥0) : ℝ) • ζ‖ ≤ K
  · dsimp only [ballInd]; rw [if_pos hz]; exact bot_le
  · dsimp only [ballInd]; rw [if_neg hz, top_le_iff]
    by_contra hne
    have h1 : (t : ℝ) * ‖ξ‖ ≤ t * K := by
      by_cases hξ : ‖ξ‖ ≤ K
      · exact mul_le_mul_of_nonneg_left hξ t.coe_nonneg
      · have : t = 0 := by
          by_contra ht0
          apply hne
          rw [if_neg hξ, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht0)]
          exact top_add _
        simp [this]
    have h2 : ((1 - t : ℝ≥0) : ℝ) * ‖ζ‖ ≤ ((1 - t : ℝ≥0) : ℝ) * K := by
      by_cases hζ : ‖ζ‖ ≤ K
      · exact mul_le_mul_of_nonneg_left hζ (NNReal.coe_nonneg _)
      · have : (1 - t : ℝ≥0) = 0 := by
          by_contra ht0
          apply hne
          rw [if_neg hζ, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht0)]
          exact add_top _
        simp [this]
    apply hz
    calc ‖(t : ℝ) • ξ + ((1 - t : ℝ≥0) : ℝ) • ζ‖
        ≤ (t : ℝ) * ‖ξ‖ + ((1 - t : ℝ≥0) : ℝ) * ‖ζ‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg t.coe_nonneg,
            Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      _ ≤ (t : ℝ) * K + ((1 - t : ℝ≥0) : ℝ) * K := add_le_add h1 h2
      _ = K := by rw [ht']; ring

theorem lowerSemicontinuous_ballInd (K : ℝ) : LowerSemicontinuous (ballInd (m := m) (N := N) K) := by
  intro x y hy
  by_cases hx : ‖x‖ ≤ K
  · simp [ballInd, hx] at hy
  · have hopen : IsOpen {η : Mat m N | K < ‖η‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (not_le.1 hx)] with z hz
    simp only [ballInd, if_neg (not_le.2 hz)]
    simp [ballInd, hx] at hy
    exact hy

theorem dom_ballInd (K : ℝ) : dom (ballInd (m := m) (N := N) K) = closedBall 0 K := by
  ext η
  simp only [dom, mem_ofPred_eq, ballInd, mem_closedBall, dist_zero_right]
  split_ifs with h <;> simp [h]

/-- Step 2: on a cube `Q_ρ(0)`, from `C¹_c` to `W^{1,∞}_0` test functions (smooth approximation
with gradients in `B(0,K+1)`). -/
theorem le_W1inf0_cube_of_aff (hfin : ∀ ξ, f ξ ≠ ⊤) (hc : Continuous f) {ρ : ℝ} (hρ : 0 < ρ)
    (haff : ∀ ξ, ∀ ψ ∈ (Aff0 (cube ρ (0 : Sp N)) : Set (Sp N → Tgt m)),
      f ξ * volume (cube ρ (0 : Sp N)) ≤ ∫⁻ y in cube ρ 0, f (ξ + fderiv ℝ ψ y))
    (ξ : Mat m N) {φ : Sp N → Tgt m} (hφ : φ ∈ (W1inf0 (cube ρ (0 : Sp N)) : Set (Sp N → Tgt m))) :
    f ξ * volume (cube ρ (0 : Sp N)) ≤ ∫⁻ y in cube ρ 0, f (ξ + fderiv ℝ φ y) := by
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  set Q := cube ρ (0 : Sp N)
  have hQb : Bornology.IsBounded Q := isBounded_cube _ _
  have hu : (φ, fderiv ℝ φ) ∈ W1p0 (ENNReal.ofReal 1) Q := lipschitz_mem_W1p0 hQb hK h0
  set Ψ := ballInd (m := m) (N := N) ((K : ℝ) + 1)
  have hdom : (0 : Mat m N) ∈ interior (dom Ψ) := by
    rw [dom_ballInd, interior_closedBall _ (by positivity)]
    simp; positivity
  have hE : ∫⁻ z in Q, Ψ ((φ, fderiv ℝ φ).2 z) < ⊤ := by
    have : ∀ z, Ψ (fderiv ℝ φ z) = 0 := fun z => by
      simp only [Ψ, ballInd]
      rw [if_pos ((norm_fderiv_le_of_lipschitz ℝ hK).trans (by linarith))]
    simp [this]
  obtain ⟨g, t, ht1, hgC, hgs, hgQ, hgd, hgae, -⟩ :=
    exists_smooth_approx_W1p0 (m := m) le_rfl hρ hu (convexENN_ballInd _)
      (lowerSemicontinuous_ballInd _) hdom hE
  have hgb : ∀ n y, ‖fderiv ℝ (g n) y‖ ≤ (K : ℝ) + 1 := fun n y => by
    obtain ⟨η, hη, hηeq⟩ := hgd n y
    rw [dom_ballInd, closure_closedBall] at hη
    · rw [← hηeq, norm_smul, Real.norm_of_nonneg (t n).coe_nonneg]
      have hη' : ‖η‖ ≤ (K : ℝ) + 1 := by simpa [mem_closedBall, dist_zero_right] using hη
      have : ((t n : ℝ≥0) : ℝ) ≤ 1 := (ht1 n).le
      nlinarith [norm_nonneg η, (t n).2]
  have hc1 : ∀ n, f ξ * volume Q ≤ ∫⁻ y in Q, f (ξ + fderiv ℝ (g n) y) := fun n =>
    le_C1_of_aff hfin hc (isOpen_cube _ _) hQb haff ξ (hgC n) (hgs n) (hgQ n)
  obtain ⟨B, hBt, hB⟩ := exists_bound_closedBall hfin hc (‖ξ‖ + K + 1)
  have hlim : Tendsto (fun n => ∫⁻ y in Q, f (ξ + fderiv ℝ (g n) y)) atTop
      (𝓝 (∫⁻ y in Q, f (ξ + fderiv ℝ φ y))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => B) (fun n => ?_) (fun n => ?_)
      ?_ ?_
    · exact hc.measurable.comp (measurable_const.add (measurable_fderiv ℝ (g n)))
    · refine Eventually.of_forall fun y => hB _ ?_
      calc ‖ξ + fderiv ℝ (g n) y‖ ≤ ‖ξ‖ + ‖fderiv ℝ (g n) y‖ := norm_add_le _ _
        _ ≤ ‖ξ‖ + K + 1 := by linarith [hgb n y]
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top hBt hQb.measure_lt_top.ne
    · filter_upwards [hgae] with y hy
      exact (hc.tendsto _).comp (tendsto_const_nhds.add hy)
  exact ge_of_tendsto' hlim hc1

/-- **Key step**: a finite continuous `f` satisfying the `Aff₀` inequality on the cubes is
quasiconvex. -/
theorem isQuasiconvex_of_aff [NeZero N] (hfin : ∀ ξ, f ξ ≠ ⊤) (hc : Continuous f)
    (haff : ∀ ρ > 0, ∀ ξ, ∀ ψ ∈ (Aff0 (cube ρ (0 : Sp N)) : Set (Sp N → Tgt m)),
      f ξ * volume (cube ρ (0 : Sp N)) ≤ ∫⁻ y in cube ρ 0, f (ξ + fderiv ℝ ψ y)) :
    IsQuasiconvex f := by
  intro ξ D hD hDb hDne hDf φ hφ
  obtain ⟨r, hr⟩ := hDb.subset_ball (0 : Sp N)
  set ρ := 2 * max r 1
  have hρ : 0 < ρ := by positivity
  set Q := cube ρ (0 : Sp N)
  have hDQ : D ⊆ Q := by
    rw [show Q = ball 0 (ρ / 2) from cube_eq_ball hρ 0]
    exact hr.trans (ball_subset_ball (by simp [ρ]))
  have hφQ : φ ∈ (W1inf0 Q : Set (Sp N → Tgt m)) :=
    ⟨hφ.1, fun y hy => hφ.2 y fun h => hy (hDQ h)⟩
  have hQ := le_W1inf0_cube_of_aff hfin hc hρ (haff ρ hρ) ξ hφQ
  have hD0 : volume D ≠ 0 := (volume_pos_of_isOpen_nonempty hD hDne).ne'
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hQt : volume Q ≠ ⊤ := (isBounded_cube _ _).measure_lt_top.ne
  -- on `Q ∖ D`, `∇φ = 0` a.e. (off `cl D`, `φ ≡ 0`; `∂D` is null)
  have hout : ∫⁻ y in Q \ D, f (ξ + fderiv ℝ φ y) = f ξ * volume (Q \ D) := by
    have hnull : volume (Q \ D ∩ frontier D) = 0 := measure_mono_null inter_subset_right hDf
    have hae : ∀ᵐ y ∂volume, y ∈ Q \ D → f (ξ + fderiv ℝ φ y) = f ξ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyQD
      have hycl : y ∉ closure D := fun h => hy ⟨hyQD, by
        rw [hD.frontier_eq]; exact ⟨h, hyQD.2⟩⟩
      have hloc : φ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hycl] with z hz
        exact hφ.2 z fun h => hz (subset_closure h)
      rw [hloc.fderiv_eq]
      simp
    rw [setLIntegral_congr_fun_ae ((isOpen_cube _ _).measurableSet.diff hD.measurableSet) hae,
      setLIntegral_const]
  have hsplit : ∫⁻ y in Q, f (ξ + fderiv ℝ φ y) =
      (∫⁻ y in D, f (ξ + fderiv ℝ φ y)) + f ξ * volume (Q \ D) := by
    rw [← lintegral_inter_add_sdiff _ Q hD.measurableSet, inter_eq_right.2 hDQ, hout]
  have hvol : volume Q = volume D + volume (Q \ D) := by
    rw [← measure_union disjoint_sdiff_right ((isOpen_cube _ _).measurableSet.diff hD.measurableSet),
      union_diff_cancel hDQ]
  rw [hsplit, hvol, mul_add] at hQ
  have hfin2 : f ξ * volume (Q \ D) ≠ ⊤ :=
    ENNReal.mul_ne_top (hfin ξ) (ne_top_of_le_ne_top hQt (measure_mono diff_subset))
  have h3 : f ξ * volume D ≤ ∫⁻ y in D, f (ξ + fderiv ℝ φ y) :=
    (ENNReal.add_le_add_iff_right hfin2).1 hQ
  calc f ξ = (volume D)⁻¹ * (f ξ * volume D) := by
        rw [mul_comm (f ξ), ← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]
    _ ≤ _ := by gcongr

end Key

/-! ### Theorems A.3, A.4 and Remark A.5 -/

/-- **Theorem A.4** (`DacorognaTheorem-bis`): if `𝒵L(x,·)` is finite then `𝒬L(x,·) = 𝒵L(x,·)`;
in particular `𝒵L(x,·)` is quasiconvex. -/
theorem theorem_A4 [NeZero N] (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N)
    (hfin : ∀ ξ, Zenv L x ξ ≠ ⊤) :
    Qenv (L x) = Zenv L x ∧ IsQuasiconvex (Zenv L x) := by
  have hq : IsQuasiconvex (Zenv L x) := by
    refine isQuasiconvex_of_aff hfin (prop_A1_c L x hfin) fun ρ hρ ξ ψ hψ => ?_
    have hQne : (cube ρ (0 : Sp N)).Nonempty := ⟨0, by
      rw [cube_eq_ball hρ]; exact mem_ball_self (by positivity)⟩
    have h := prop_A1_d L (isOpen_cube ρ 0) (isBounded_cube _ _) hQne (volume_frontier_cube _ _)
      x ξ hψ
    have hD0 : volume (cube ρ (0 : Sp N)) ≠ 0 :=
      (volume_pos_of_isOpen_nonempty (isOpen_cube _ _) hQne).ne'
    have hDt : volume (cube ρ (0 : Sp N)) ≠ ⊤ := (isBounded_cube _ _).measure_lt_top.ne
    calc Zenv L x ξ * volume (cube ρ (0 : Sp N)) ≤
          (volume (cube ρ (0 : Sp N)))⁻¹ * (∫⁻ y in cube ρ 0, Zenv L x (ξ + fderiv ℝ ψ y)) *
            volume (cube ρ (0 : Sp N)) := by gcongr
      _ = _ := by rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hD0 hDt, one_mul]
  exact ⟨le_antisymm (Qenv_le_Zenv L x) (le_Qenv hq (Zenv_le_self L x)), hq⟩

/-- **Remark A.5**: if `𝒵̂L(x,·)` is finite then `𝒬L = 𝒵̂L = 𝒵L` at `x`. -/
theorem remark_A5 [NeZero N] (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N)
    (hfin : ∀ ξ, Zaff (L x) ξ ≠ ⊤) :
    Qenv (L x) = Zaff (L x) ∧ Zaff (L x) = Zenv L x := by
  obtain ⟨-, -, hc, hd⟩ := remark_A2 (L x)
  have hq : IsQuasiconvex (Zaff (L x)) := by
    refine isQuasiconvex_of_aff hfin (hc hfin) fun ρ hρ ξ ψ hψ => ?_
    have hQne : (cube ρ (0 : Sp N)).Nonempty := ⟨0, by
      rw [cube_eq_ball hρ]; exact mem_ball_self (by positivity)⟩
    have h := hd (cube ρ 0) (isOpen_cube ρ 0) (isBounded_cube _ _) hQne
      (volume_frontier_cube _ _) ξ ψ hψ
    have hD0 : volume (cube ρ (0 : Sp N)) ≠ 0 :=
      (volume_pos_of_isOpen_nonempty (isOpen_cube _ _) hQne).ne'
    have hDt : volume (cube ρ (0 : Sp N)) ≠ ⊤ := (isBounded_cube _ _).measure_lt_top.ne
    calc Zaff (L x) ξ * volume (cube ρ (0 : Sp N)) ≤
          (volume (cube ρ (0 : Sp N)))⁻¹ * (∫⁻ y in cube ρ 0, Zaff (L x) (ξ + fderiv ℝ ψ y)) *
            volume (cube ρ (0 : Sp N)) := by gcongr
      _ = _ := by rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hD0 hDt, one_mul]
  -- `𝒵̂L ≤ 𝒬L ≤ 𝒵L ≤ 𝒵̂L`
  have h1 : Zaff (L x) ≤ Qenv (L x) := le_Qenv hq (Zaff_le (L x))
  have h2 : Qenv (L x) ≤ Zenv L x := Qenv_le_Zenv L x
  have h3 : Zenv L x ≤ Zaff (L x) := fun ξ => by
    rw [Zenv_eq_ZU]; exact ZU_le_Zaff (L x) ξ
  exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm (h1.trans h2) h3⟩

/-- **Theorem A.3** (`DacorognaTheorem`, [Dacorogna, Theorem 6.9]): if `L(x,·)` is finite then
`𝒬L = 𝒵̂L = 𝒵L` at `x` (no measurability or local boundedness of `L` is needed). -/
theorem theorem_A3 [NeZero N] (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N)
    (hfin : ∀ ξ, L x ξ ≠ ⊤) :
    Qenv (L x) = Zaff (L x) ∧ Zaff (L x) = Zenv L x :=
  remark_A5 L x fun ξ => ne_top_of_le_ne_top (hfin ξ) (Zaff_le (L x) ξ)

end StochHomog
