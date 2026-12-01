import StochHomog.Prop316ii
import StochHomog.CitedFonseca
import Homogenization.Step3
import Homogenization.AffSobolev

/-!
# Proof of the cited result `CitedLscQuasiconvex` ([Dacorogna]: l.s.c. ⇒ quasiconvexity)

If `u ↦ ∫_O f(∇u)` is lower semicontinuous for the strong `Lᵖ(O)`-convergence of `W^{1,p}(O)`
functions, `f` continuous with `p`-growth, then `f` is quasiconvex (`citedLscQuasiconvex`).

For `ξ` and `φ ∈ W^{1,∞}_0(Y)`, take a cube `Q ⊆ O` and, for `δ → 0`, a Vitali covering of `Q`
by disjoint cubes of side `≤ δ` (up to a null set); `u_δ = ξ x + ∑_k r_k φ((x - c_k)/r_k)`
(`exists_glue_cells`) tends uniformly to `u = ξ x`, and
`∫_O f(∇u_δ) = f(ξ)|O ∖ Q| + |Q| ∫_Y f(ξ + ∇φ)`. The lower semicontinuity gives
`f(ξ)|O| ≤ f(ξ)|O ∖ Q| + |Q| ∫_Y f(ξ + ∇φ)`, i.e. `f(ξ) ≤ ∫_Y f(ξ + ∇φ)`.
(Only the finiteness of `f(ξ)` is used, not the continuity of `f`.)
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- A function of `W^{1,∞}_0(cube 1 0)` with constant `K` is bounded by `K`. -/
theorem norm_le_of_W1inf0_cube [NeZero N] {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (h0 : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0) (y : Sp N) : ‖φ y‖ ≤ K := by
  by_cases hy : y ∈ cube 1 (0 : Sp N)
  · set y' : Sp N := y + Pi.single 0 1
    have hy' : y' ∉ cube 1 (0 : Sp N) := by
      intro h
      have h1 := (Set.mem_pi.1 h) 0 (mem_univ _)
      have h2 := (Set.mem_pi.1 hy) 0 (mem_univ _)
      simp only [y', Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, mem_Ioo] at h1 h2
      linarith [h1.2, h2.1]
    have hd : dist y y' ≤ 1 := by
      rw [dist_eq_norm, show y - y' = -Pi.single 0 1 by simp [y'], norm_neg]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    calc ‖φ y‖ = dist (φ y) (φ y') := by rw [h0 y' hy', dist_zero_right]
      _ ≤ K * dist y y' := hK.dist_le_mul y y'
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one _
  · rw [h0 y hy, norm_zero]; exact NNReal.coe_nonneg K

/-- **Gluing rescaled copies of `φ` in an open set `Q`**, at scale `≤ δ`: the glued function is
`K`-Lipschitz, vanishes off `Q`, is bounded by `δK` up to a factor `2`, has zero derivative off
`cl Q`, and `∫_Q G(ζ + ∇F) = |Q| ∫_{cube 1 0} G(ζ + ∇φ)`. -/
theorem exists_glue_cells [NeZero N] {Q : Set (Sp N)} (hQo : IsOpen Q) {φ : Sp N → Tgt m}
    {K : ℝ≥0} (hK : LipschitzWith K φ) (h0 : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ F : Sp N → Tgt m, LipschitzWith K F ∧ (∀ x ∉ Q, F x = 0) ∧
      (∀ x, ‖F x‖ ≤ 2 * δ * K) ∧ (∀ x ∉ closure Q, fderiv ℝ F x = 0) ∧
      ∀ (G : Mat m N → ℝ≥0∞) (ζ : Mat m N),
        ∫⁻ x in Q, G (ζ + fderiv ℝ F x) = volume Q * ∫⁻ y in cube 1 0, G (ζ + fderiv ℝ φ y) := by
  obtain ⟨u, huc, hu, hud, hucov⟩ := exists_vitali_cells hQo hδ
  have : Countable u := huc.to_subtype
  set c : u → Sp N := fun k => k.1.1
  set r : u → ℝ := fun k => 2 * k.1.2
  set O : u → Set (Sp N) := fun k => cube (r k) (c k)
  have hr : ∀ k, 0 < r k := fun k => by have := (hu k.1 k.2).1; simp only [r]; linarith
  have hrδ : ∀ k, r k ≤ 2 * δ := fun k => by have := (hu k.1 k.2).2.1; simp only [r]; linarith
  have hOQ : ∀ k, O k ⊆ Q := fun k => (hu k.1 k.2).2.2
  have hOo : ∀ k, IsOpen (O k) := fun k => isOpen_cube _ _
  have hOd : Pairwise fun k k' => Disjoint (O k) (O k') := fun k k' hne =>
    hud k.2 k'.2 (Subtype.coe_injective.ne hne)
  set f : u → Sp N → Tgt m := fun k => zcopy φ (r k) (c k)
  have hf : ∀ k, LipschitzWith K (f k) := fun k => zcopy_lipschitz (hr k) _ hK
  have hf0 : ∀ k, ∀ y ∉ O k, f k y = 0 := fun k y hy => zcopy_eq_zero (hr k) _ h0 hy
  set F : Sp N → Tgt m := fun x => ∑' k, f k x
  have hFL : LipschitzWith K F := lipschitzWith_tsum_cells hOo hOd hf hf0
  have hF0 : ∀ x ∉ Q, F x = 0 := fun x hx =>
    tsum_cells_of_notMem hf0 fun k hk => hx (hOQ k hk)
  refine ⟨F, hFL, hF0, fun x => ?_, fun x hx => ?_, fun G ζ => ?_⟩
  · -- the bound
    by_cases hx : ∃ k, x ∈ O k
    · obtain ⟨k, hk⟩ := hx
      rw [show F x = f k x from tsum_cells_of_mem hOd hf0 hk]
      simp only [f, zcopy, inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos (hr k)]
      calc r k * ‖φ (affMap (r k) (c k) x)‖ ≤ (2 * δ) * K :=
            mul_le_mul (hrδ k) (norm_le_of_W1inf0_cube hK h0 _) (norm_nonneg _) (by linarith)
        _ = 2 * δ * K := rfl
    · push Not at hx
      rw [show F x = 0 from tsum_cells_of_notMem hf0 hx, norm_zero]; positivity
  · -- zero derivative off `cl Q`
    have hev : F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact hF0 y fun h => hy (subset_closure h)
    rw [hev.fderiv_eq, fderiv_const_apply]
  · -- the energy
    have hcovQ : volume (Q \ ⋃ k, O k) = 0 := by
      refine measure_mono_null (fun y hy => ?_) hucov
      refine ⟨hy.1, fun h => hy.2 ?_⟩
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hya⟩
    have haeQ : (Q : Set (Sp N)) =ᵐ[volume] ⋃ k, O k :=
      (ae_eq_set).2 ⟨hcovQ, by rw [sdiff_eq_empty.2 (iUnion_subset hOQ), measure_empty]⟩
    have hcell : ∀ k, ∫⁻ x in O k, G (ζ + fderiv ℝ F x) =
        volume (O k) * ∫⁻ y in cube 1 0, G (ζ + fderiv ℝ φ y) := fun k => by
      have heq : ∫⁻ x in O k, G (ζ + fderiv ℝ F x) = ∫⁻ x in O k, G (ζ + fderiv ℝ (f k) x) := by
        refine setLIntegral_congr_fun (hOo k).measurableSet fun x hx => ?_
        have hloc : F =ᶠ[𝓝 x] f k := by
          filter_upwards [(hOo k).mem_nhds hx] with z hz using tsum_cells_of_mem hOd hf0 hz
        rw [hloc.fderiv_eq]
      rw [heq, lintegral_zcopy (hr k) (c k) G φ ζ, volume_cube, ENNReal.ofReal_pow (hr k).le]
    have hsum : ∑' k, volume (O k) = volume Q := by
      rw [← measure_iUnion hOd (fun k => (hOo k).measurableSet)]
      exact (measure_congr haeQ).symm
    rw [setLIntegral_congr haeQ, lintegral_iUnion (fun k => (hOo k).measurableSet) hOd]
    simp_rw [hcell]
    rw [ENNReal.tsum_mul_right, hsum]

/-- `∫_{cube 1 0} G(ξ + ∇φ(· + c₀)) = ∫_Y G(ξ + ∇φ)` (translation of the unit cell). -/
theorem lintegral_Ycube_translate (G : Mat m N → ℝ≥0∞) (ξ : Mat m N) (φ : Sp N → Tgt m) :
    ∫⁻ y in cube 1 (0 : Sp N), G (ξ + fderiv ℝ (fun y => φ (y + fun _ => 1 / 2)) y) =
      ∫⁻ x in Ycube, G (ξ + fderiv ℝ φ x) := by
  set c₀ : Sp N := fun _ => 1 / 2
  have h : (Ycube : Set (Sp N)) = (· + -c₀) ⁻¹' cube 1 0 := cube_eq_preimage_add 1 _
  have hpre : (· + c₀) ⁻¹' (Ycube : Set (Sp N)) = cube 1 0 := by
    rw [h, ← preimage_comp]
    convert preimage_id (s := cube 1 (0 : Sp N)) using 2
    funext y; simp
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) c₀
  have hemb : MeasurableEmbedding (fun y : Sp N => y + c₀) :=
    (MeasurableEquiv.addRight c₀).measurableEmbedding
  simp_rw [fderiv_comp_add_right]
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb hemb (fun x => G (ξ + fderiv ℝ φ x)) Ycube

/-- **[Dacorogna]**: the cited result `CitedLscQuasiconvex` holds. -/
theorem citedLscQuasiconvex [NeZero N] (p : ℝ≥0∞) : CitedLscQuasiconvex N m p := by
  intro O hOo hOb hOne f _ hgrowth hlsc ξ φ hφ
  set c₀ : Sp N := fun _ => 1 / 2
  -- the corrector on `cube 1 0`
  set φ' : Sp N → Tgt m := fun y => φ (y + c₀)
  have hφ' : φ' ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) := by
    have h := comp_add_mem_W1inf0 hφ c₀
    have hpre : (· + c₀) ⁻¹' (Ycube : Set (Sp N)) = cube 1 0 := by
      rw [show (Ycube : Set (Sp N)) = (· + -c₀) ⁻¹' cube 1 0 from cube_eq_preimage_add 1 _,
        ← preimage_comp]
      convert preimage_id (s := cube 1 (0 : Sp N)) using 2
      funext y; simp
    rwa [hpre] at h
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ'
  set I := ∫⁻ y in cube 1 (0 : Sp N), f (ξ + fderiv ℝ φ' y)
  have hI : I = ∫⁻ x in Ycube, f (ξ + fderiv ℝ φ x) := lintegral_Ycube_translate f ξ φ
  rw [← hI]
  -- a cube `Q ⊆ O`
  obtain ⟨x₀, hx₀⟩ := hOne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hOo x₀ hx₀
  set Q := cube R x₀
  have hQO : Q ⊆ O := by
    show cube R x₀ ⊆ O
    rw [cube_eq_ball hR x₀]; exact (ball_subset_ball (by linarith)).trans hball
  have hQ0 : volume Q ≠ 0 := volume_cube_ne_zero' hR x₀
  have hQt : volume Q ≠ ⊤ := volume_cube_ne_top R x₀
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  -- the glued functions
  have hglue := fun n : ℕ => exists_glue_cells (isOpen_cube R x₀) hK h0
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  choose F hFL hF0 hFb hFd hFint using hglue
  have hLip : ∀ n, LipschitzWith (‖ξ‖₊ + K) fun x => ξ x + F n x := fun n =>
    ξ.lipschitz.add (hFL n)
  set us : ℕ → W1p N m p O := fun n =>
    { toFun := fun x => ξ x + F n x
      grad := fderiv ℝ fun x => ξ x + F n x
      memLp := memLp_of_lipschitzWith hOo hOb (hLip n)
      memLp_grad := memLp_fderiv_of_lipschitzWith hOb (hLip n)
      weak := LipschitzWith.hasWeakGrad (hLip n) O }
  set u : W1p N m p O := W1p.affine hOb 0 ξ 0
  -- convergence
  have hconv : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O))
      atTop (𝓝 0) := by
    have hbound : ∀ n, eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O) ≤
        volume.restrict O univ ^ p.toReal⁻¹ * ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)) * K) := by
      intro n
      refine eLpNorm_le_of_ae_bound (Eventually.of_forall fun x => ?_)
      have : (us n).toFun x - u.toFun x = F n x := by
        simp [us, u, W1p.affine, affX, affineMap]
      rw [Pi.sub_apply, this]
      exact hFb n x
    have hlim : Tendsto (fun n : ℕ => volume.restrict O univ ^ p.toReal⁻¹ *
        ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)) * K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) * K) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ) |>.mul_const (K : ℝ)
        simpa using this
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      have hfin : volume.restrict O univ ^ p.toReal⁻¹ ≠ ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hOt
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hfin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) hbound
  have hineq := hlsc u us hconv
  -- the energies
  have hfu : ∫⁻ x in O, f (u.grad x) = f ξ * volume O := by
    simp only [u, W1p.affine]; rw [setLIntegral_const]
  have hfn : ∀ n, ∫⁻ x in O, f ((us n).grad x) = f ξ * volume (O \ Q) + volume Q * I := by
    intro n
    have hae : ∀ᵐ x ∂volume, fderiv ℝ (fun x => ξ x + F n x) x = ξ + fderiv ℝ (F n) x := by
      filter_upwards [(hFL n).ae_differentiableAt (μ := volume)] with x hx
      rw [fderiv_fun_add ξ.differentiableAt hx, ξ.fderiv]
    have h1 : ∫⁻ x in O, f ((us n).grad x) = ∫⁻ x in O, f (ξ + fderiv ℝ (F n) x) :=
      lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => by simp only [us, hx]))
    rw [h1, ← lintegral_inter_add_diff _ O (isOpen_cube R x₀).measurableSet,
      inter_eq_right.2 hQO, hFint n f ξ, add_comm]
    congr 1
    have h2 : ∫⁻ x in O \ Q, f (ξ + fderiv ℝ (F n) x) = ∫⁻ _ in O \ Q, f ξ := by
      refine lintegral_congr_ae ?_
      have hfr : ∀ᵐ x ∂(volume.restrict (O \ Q)), x ∉ frontier Q :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_frontier_cube R x₀))
      filter_upwards [hfr, ae_restrict_mem (hOo.measurableSet.diff
        (isOpen_cube R x₀).measurableSet)] with x hx hxm
      have hxc : x ∉ closure Q := fun h => hx ⟨h, by
        rw [(isOpen_cube R x₀).interior_eq]; exact hxm.2⟩
      rw [hFd n x hxc, add_zero]
    rw [h2, setLIntegral_const]
  simp_rw [hfn] at hineq
  rw [hfu, liminf_const] at hineq
  -- cancellation
  obtain ⟨β, hβ⟩ := hgrowth
  have hfξ : f ξ ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top⟩)) (hβ ξ)
  have hsplit : volume O = volume (O \ Q) + volume Q := by
    rw [← measure_diff_add_inter O (isOpen_cube R x₀).measurableSet, inter_eq_right.2 hQO]
  rw [hsplit, mul_add] at hineq
  have hOQt : f ξ * volume (O \ Q) ≠ ⊤ :=
    ENNReal.mul_ne_top hfξ (ne_top_of_le_ne_top hOt (measure_mono diff_subset))
  have h3 : f ξ * volume Q ≤ volume Q * I := (ENNReal.add_le_add_iff_left hOQt).1 hineq
  rw [mul_comm] at h3
  exact (ENNReal.mul_le_mul_iff_right hQ0 hQt).1 h3

end StochHomog
