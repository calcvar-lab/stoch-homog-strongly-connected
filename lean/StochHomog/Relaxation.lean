import StochHomog.StrongConnectedness
import Homogenization.GammaConvergence

/-!
# A variant of a classical property of the Γ-convergence (§2.3 of the paper)

Formalization of Proposition `ProPerTy-oF-Gamma-CVg` (Proposition 2.13): the
`Γ(Lᵖ(V_ε, V))`-lower and upper limits are not changed when each `F_ε` is replaced by its
relaxed functional `F̄_ε`, the lower semicontinuous envelope of `F_ε` with respect to the
`Lᵖ(V_ε)`-convergence.

`W1p N m p (V ε)` carries the (pseudo-)distance of `Lᵖ(V_ε;ℝᵐ)`, so that `F̄_ε` is
`Homogenization.lscEnv (F ε)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Set (Sp N)} {Ve : ℝ → Set (Sp N)}

/-- The relaxed functional `F̄_ε(u) = inf { liminf F_ε(uₙ) : uₙ → u in Lᵖ(V_ε) }`. -/
noncomputable def relaxed (F : ∀ ε, W1p N m p (Ve ε) → ℝ≥0∞) (ε : ℝ) :
    W1p N m p (Ve ε) → ℝ≥0∞ :=
  lscEnv (F ε)

/-- The key step of the proof of Proposition 2.13: every family `v_ε → u` in `Lᵖ(V_ε, V)` can be
replaced by a family `w_ε → u` with `F_ε(w_ε) ≤ F̄_ε(v_ε) + ε`. -/
theorem exists_approx_relaxed (hsub : ∀ ε, Ve ε ⊆ V) (F : ∀ ε, W1p N m p (Ve ε) → ℝ≥0∞)
    {u : W1p N m p V} {v : ∀ ε, W1p N m p (Ve ε)}
    (hv : LpConv p Ve (fun ε => (v ε).toFun) u.toFun) :
    ∃ w : ∀ ε, W1p N m p (Ve ε), LpConv p Ve (fun ε => (w ε).toFun) u.toFun ∧
      ∀ ε, 0 < ε → F ε (w ε) ≤ relaxed F ε (v ε) + ENNReal.ofReal ε := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have key : ∀ ε : ℝ, ∃ w : W1p N m p (Ve ε), 0 < ε →
      edist w (v ε) ≤ ENNReal.ofReal ε ∧ F ε w ≤ relaxed F ε (v ε) + ENNReal.ofReal ε := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨w, hw1, hw2⟩ := exists_near_le_lscEnv (F ε) (v ε) (ENNReal.ofReal_pos.2 hε)
      exact ⟨w, fun _ => ⟨hw1.le, hw2⟩⟩
    · exact ⟨v ε, fun h => absurd h hε⟩
  choose w hw using key
  refine ⟨w, ?_, fun ε hε => (hw ε hε).2⟩
  -- `‖w_ε - u‖ ≤ ‖w_ε - v_ε‖ + ‖v_ε - u‖ ≤ ε + ‖v_ε - u‖`
  have hsum : Tendsto (fun ε => ENNReal.ofReal ε +
      eLpNorm ((v ε).toFun - u.toFun) p (volume.restrict (Ve ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_ofReal_nhdsGT_zero.add hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hu : AEStronglyMeasurable u.toFun (volume.restrict (Ve ε)) :=
    u.memLp.1.mono_measure (Measure.restrict_mono (hsub ε) le_rfl)
  calc eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Ve ε))
      = eLpNorm (((w ε).toFun - (v ε).toFun) + ((v ε).toFun - u.toFun)) p
          (volume.restrict (Ve ε)) := by congr 1; abel
    _ ≤ eLpNorm ((w ε).toFun - (v ε).toFun) p (volume.restrict (Ve ε)) +
          eLpNorm ((v ε).toFun - u.toFun) p (volume.restrict (Ve ε)) :=
        eLpNorm_add_le ((w ε).memLp.1.sub (v ε).memLp.1) ((v ε).memLp.1.sub hu) hp1
    _ ≤ _ := by
        gcongr
        rw [← W1p.edist_def]
        exact (hw ε hε).1

/-- **Proposition 2.13**, `Γ-liminf` part: `Γ-liminf F_ε = Γ-liminf F̄_ε`. -/
theorem GammaLiminfOe_relaxed (hsub : ∀ ε, Ve ε ⊆ V) (F : ∀ ε, W1p N m p (Ve ε) → ℝ≥0∞)
    (u : W1p N m p V) : GammaLiminfOe (relaxed F) u = GammaLiminfOe F u := by
  apply le_antisymm
  · exact iInf₂_mono fun v _ =>
      liminf_le_liminf (Eventually.of_forall fun ε => lscEnv_le (F ε) (v ε))
  · refine le_iInf₂ fun v hv => ?_
    obtain ⟨w, hw, hFw⟩ := exists_approx_relaxed hsub F hv
    calc GammaLiminfOe F u ≤ liminf (fun ε => F ε (w ε)) (𝓝[>] 0) := iInf₂_le w hw
      _ ≤ liminf (fun ε => relaxed F ε (v ε) + ENNReal.ofReal ε) (𝓝[>] 0) :=
          liminf_le_liminf (by filter_upwards [self_mem_nhdsWithin] with ε hε using hFw ε hε)
      _ = liminf (fun ε => relaxed F ε (v ε)) (𝓝[>] 0) :=
          ENNReal.liminf_add_of_right_tendsto_zero tendsto_ofReal_nhdsGT_zero _

/-- **Proposition 2.13**, `Γ-limsup` part: `Γ-limsup F_ε = Γ-limsup F̄_ε`. -/
theorem GammaLimsupOe_relaxed (hsub : ∀ ε, Ve ε ⊆ V) (F : ∀ ε, W1p N m p (Ve ε) → ℝ≥0∞)
    (u : W1p N m p V) : GammaLimsupOe (relaxed F) u = GammaLimsupOe F u := by
  apply le_antisymm
  · exact iInf₂_mono fun v _ =>
      limsup_le_limsup (Eventually.of_forall fun ε => lscEnv_le (F ε) (v ε))
  · refine le_iInf₂ fun v hv => ?_
    obtain ⟨w, hw, hFw⟩ := exists_approx_relaxed hsub F hv
    calc GammaLimsupOe F u ≤ limsup (fun ε => F ε (w ε)) (𝓝[>] 0) := iInf₂_le w hw
      _ ≤ limsup (fun ε => relaxed F ε (v ε) + ENNReal.ofReal ε) (𝓝[>] 0) :=
          limsup_le_limsup (by filter_upwards [self_mem_nhdsWithin] with ε hε using hFw ε hε)
      _ ≤ limsup (fun ε => relaxed F ε (v ε)) (𝓝[>] 0) := limsup_add_ofReal_le _

/-- Consequence: `{F_ε}` and `{F̄_ε}` have the same `Γ(Lᵖ(V_ε,V))`-limit. -/
theorem gammaConvergesOe_relaxed_iff (hsub : ∀ ε, Ve ε ⊆ V)
    (F : ∀ ε, W1p N m p (Ve ε) → ℝ≥0∞) (Flim : W1p N m p V → ℝ≥0∞) :
    GammaConvergesOe (relaxed F) Flim ↔ GammaConvergesOe F Flim := by
  simp only [GammaConvergesOe, GammaLiminfOe_relaxed hsub, GammaLimsupOe_relaxed hsub]

end StochHomog
