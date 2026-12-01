import StochHomog.BiLip
import Homogenization.LpContinuity

/-!
# Extension across a Lipschitz graph by reflection (towards `CitedCellExtension`)

For `g` Lipschitz not depending on `z₀`, `D⁺ = {g(z) < z₀}` and the reflection
`R(z) = (2g(z) - z₀, z')`, every `u ∈ W^{1,p}(D⁺)` extends to `w ∈ W^{1,p}(ℝᴺ)` with `w = u ∘ R`
below the graph.

This file: tools.
* `tendsto_eLpNorm_translate_sub`: continuity of translations in `Lᵖ(ℝᴺ)`;
* `volume_graph_eq_zero`: the graph of a Lipschitz function of `z'` is Lebesgue-null.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Convolution

namespace StochHomog

open Homogenization

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- For `c` continuous with compact support, `‖c(· + h) - c‖_p → 0` as `h → 0`. -/
theorem tendsto_eLpNorm_translate_sub_of_continuous {p : ℝ≥0∞} {c : Sp N → E}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    Tendsto (fun h : Sp N => eLpNorm (fun x => c (x + h) - c x) p volume) (𝓝 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  set R' := max R 0
  have hR0 : 0 ≤ R' := le_max_right _ _
  have hR' : tsupport c ⊆ closedBall 0 R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hzero : ∀ y, R' < ‖y‖ → c y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR' h; rw [mem_closedBall, dist_zero_right] at this; linarith
  set B : Set (Sp N) := closedBall 0 (R' + 1)
  have hVB : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set V : ℝ≥0∞ := volume B ^ p.toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hVB
  have hUC := hcs.uniformContinuous_of_continuous hc
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hV hε.ne'
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuous_iff.1 hUC η hη
  filter_upwards [Metric.ball_mem_nhds (0 : Sp N) (lt_min hδ one_pos)] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_left _ _)
  have hsupp : support (fun x => c (x + h) - c x) ⊆ B := by
    intro x hx
    by_contra hxB
    rw [mem_closedBall, dist_zero_right, not_le] at hxB
    apply hx
    have h1 : R' < ‖x + h‖ := by
      have := norm_sub_norm_le x (-h); rw [sub_neg_eq_add, norm_neg] at this; linarith
    simp only [hzero _ h1, hzero x (by linarith), sub_zero]
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  refine (eLpNorm_le_of_ae_bound (C := η) (Eventually.of_forall fun x => ?_)).trans ?_
  · have hd : dist (x + h) x < δ := by rw [dist_eq_norm, add_sub_cancel_left]; exact hhδ
    rw [← dist_eq_norm]; exact (hδU hd).le
  · rw [Measure.restrict_apply_univ, ENNReal.ofReal_coe_nnreal, mul_comm]
    exact hηε.le

/-- **Continuity of translations in `Lᵖ(ℝᴺ)`**, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_translate_sub [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) {g : Sp N → E}
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    Tendsto (fun h : Sp N => eLpNorm (fun x => g (x + h) - g x) (ENNReal.ofReal p) volume) (𝓝 0)
      (𝓝 0) := by
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  set δ : ℝ≥0∞ := ε / 3
  have hδ : δ ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨c, hcs, hgc, hcc, -⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le hpT hδ
  have hcpart := (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_translate_sub_of_continuous
    (p := ENNReal.ofReal p) hcc hcs)) δ (pos_iff_ne_zero.2 hδ)
  filter_upwards [hcpart] with h hrc
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) h
  have hm1 : AEStronglyMeasurable (fun x => (g - c) (x + h)) volume :=
    (hg.1.sub hcc.aestronglyMeasurable).comp_measurePreserving hmp
  have hm2 : AEStronglyMeasurable (fun x => c (x + h) - c x) volume :=
    (hcc.comp (continuous_add_right h)).aestronglyMeasurable.sub hcc.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (c - g) volume := hcc.aestronglyMeasurable.sub hg.1
  have e : (fun x => g (x + h) - g x) =
      (fun x => (g - c) (x + h)) + (fun x => c (x + h) - c x) + (c - g) := by
    funext x; simp only [Pi.add_apply, Pi.sub_apply]; abel
  have htr : eLpNorm (fun x => (g - c) (x + h)) (ENNReal.ofReal p) volume =
      eLpNorm (g - c) (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving (hg.1.sub hcc.aestronglyMeasurable) hmp
  rw [e]
  calc eLpNorm ((fun x => (g - c) (x + h)) + (fun x => c (x + h) - c x) + (c - g))
        (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x => (g - c) (x + h)) (ENNReal.ofReal p) volume +
          eLpNorm (fun x => c (x + h) - c x) (ENNReal.ofReal p) volume +
          eLpNorm (c - g) (ENNReal.ofReal p) volume := by
        refine (eLpNorm_add_le (hm1.add hm2) hm3 hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hm1 hm2 hp1
    _ ≤ δ + δ + δ := by
        gcongr
        · rw [htr]; exact hgc
        · rw [← eLpNorm_neg, neg_sub]; exact hgc
    _ = ε := by
        simp only [δ]
        rw [show ε / 3 + ε / 3 + ε / 3 = 3 * (ε / 3) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-! ### The reflection across a Lipschitz graph -/

section Refl

variable [NeZero N] {g : Sp N → ℝ} {K : ℝ≥0}

/-- The open supergraph `D⁺ = {g(z) < z₀}`. -/
def Dplus (g : Sp N → ℝ) : Set (Sp N) := {z | g z < z 0}

/-- The open subgraph `D⁻ = {z₀ < g(z)}`. -/
def Dminus (g : Sp N → ℝ) : Set (Sp N) := {z | z 0 < g z}

/-- The reflection `R(z) = (2g(z) - z₀, z')`. -/
noncomputable def refl (g : Sp N → ℝ) (z : Sp N) : Sp N := update z 0 (2 * g z - z 0)

theorem refl_apply_zero (z : Sp N) : refl g z 0 = 2 * g z - z 0 := by simp [refl]

theorem refl_apply_ne (z : Sp N) {i : Fin N} (hi : i ≠ 0) : refl g z i = z i := by
  simp [refl, hi]

theorem g_refl (hg0 : ∀ z, g z = g (update z 0 0)) (z : Sp N) : g (refl g z) = g z := by
  rw [hg0 (refl g z), hg0 z]; simp [refl]

theorem refl_refl (hg0 : ∀ z, g z = g (update z 0 0)) (z : Sp N) : refl g (refl g z) = z := by
  funext i
  by_cases hi : i = 0
  · subst hi; rw [refl_apply_zero, g_refl hg0, refl_apply_zero]; ring
  · rw [refl_apply_ne _ hi, refl_apply_ne _ hi]

theorem refl_mem_Dplus (hg0 : ∀ z, g z = g (update z 0 0)) {z : Sp N} (hz : z ∈ Dminus g) :
    refl g z ∈ Dplus g := by
  simp only [Dplus, Dminus, mem_setOf_eq] at hz ⊢
  rw [g_refl hg0, refl_apply_zero]; linarith

theorem refl_mem_Dminus (hg0 : ∀ z, g z = g (update z 0 0)) {z : Sp N} (hz : z ∈ Dplus g) :
    refl g z ∈ Dminus g := by
  simp only [Dplus, Dminus, mem_setOf_eq] at hz ⊢
  rw [g_refl hg0, refl_apply_zero]; linarith

theorem refl_of_graph {z : Sp N} (hz : z 0 = g z) : refl g z = z := by
  funext i
  by_cases hi : i = 0
  · subst hi; rw [refl_apply_zero, hz]; ring
  · rw [refl_apply_ne _ hi]

theorem refl_image_Dminus (hg0 : ∀ z, g z = g (update z 0 0)) :
    refl g '' Dminus g = Dplus g := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact refl_mem_Dplus hg0 hy
  · intro hz; exact ⟨refl g z, refl_mem_Dminus hg0 hz, refl_refl hg0 z⟩

theorem dist_refl_le (hg : LipschitzWith K g) (z y : Sp N) :
    dist (refl g z) (refl g y) ≤ (2 * K + 1) * dist z y := by
  have hd : 0 ≤ dist z y := dist_nonneg
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [refl_apply_zero, refl_apply_zero, Real.dist_eq]
    have h1 : |g z - g y| ≤ K * dist z y := by
      rw [← Real.dist_eq]; exact hg.dist_le_mul z y
    have h2 : |z 0 - y 0| ≤ dist z y := by rw [← Real.dist_eq]; exact dist_le_pi_dist z y 0
    calc |2 * g z - z 0 - (2 * g y - y 0)| = |2 * (g z - g y) - (z 0 - y 0)| := by ring_nf
      _ ≤ |2 * (g z - g y)| + |z 0 - y 0| := abs_sub _ _
      _ ≤ 2 * (K * dist z y) + dist z y := by
          rw [abs_mul, abs_two]; linarith
      _ = (2 * K + 1) * dist z y := by ring
  · rw [refl_apply_ne _ hi, refl_apply_ne _ hi]
    exact (dist_le_pi_dist z y i).trans (le_mul_of_one_le_left hd (by
      have : (0 : ℝ) ≤ K := K.2; linarith))

theorem lipschitzWith_refl (hg : LipschitzWith K g) :
    LipschitzWith (2 * K + 1) (refl g) :=
  LipschitzWith.of_dist_le_mul fun z y => by
    simpa using dist_refl_le hg z y

/-- `R` is `(2K+1)`-bi-Lipschitz. -/
theorem biLipOn_refl (hg : LipschitzWith K g) (hg0 : ∀ z, g z = g (update z 0 0))
    (s : Set (Sp N)) : BiLipOn (refl g) s (2 * K + 1) := fun x _ y _ => by
  refine ⟨?_, dist_refl_le hg x y⟩
  have := dist_refl_le hg (refl g x) (refl g y)
  rwa [refl_refl hg0, refl_refl hg0] at this

/-- The graph `{z₀ = g(z)}` is Lebesgue-null. -/
theorem volume_graph_eq_zero (hg : LipschitzWith K g) (hg0 : ∀ z, g z = g (update z 0 0)) :
    volume {z : Sp N | z 0 = g z} = 0 := by
  set P : Submodule ℝ (Sp N) := LinearMap.ker (LinearMap.proj 0)
  have hP : P ≠ ⊤ := by
    intro h
    have : (Pi.single 0 1 : Sp N) ∈ P := h ▸ Submodule.mem_top
    simp [P] at this
  have hP0 : volume (P : Set (Sp N)) = 0 := Measure.addHaar_submodule volume P hP
  set F : Sp N → Sp N := fun z => update z 0 (g z)
  have hF : LipschitzWith (K + 1) F := by
    refine LipschitzWith.of_dist_le_mul fun z y => ?_
    have hd : 0 ≤ dist z y := dist_nonneg
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp only [F, update_self]
      exact (hg.dist_le_mul z y).trans (by push_cast; nlinarith)
    · simp only [F, update_of_ne hi]
      exact (dist_le_pi_dist z y i).trans (by push_cast; nlinarith [K.2])
  have hsub : {z : Sp N | z 0 = g z} ⊆ F '' P := by
    intro z hz
    refine ⟨update z 0 0, by simp [P], ?_⟩
    simp only [F]
    rw [← hg0 z, update_idem]
    funext i
    by_cases hi : i = 0
    · subst hi; simp [hz.symm]
    · simp [hi]
  have hH : (μH[(N : ℝ)] : Measure (Sp N)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin N))
  refine measure_mono_null hsub ?_
  rw [← hH]
  refine le_antisymm ((hF.hausdorffMeasure_image_le (Nat.cast_nonneg N) _).trans ?_) bot_le
  rw [hH, hP0, mul_zero]

variable {m : ℕ}

/-- The reflected function `W = F` on `{g ≤ z₀}`, `W = F ∘ R` on `{z₀ < g}`. -/
noncomputable def reflFun (g : Sp N → ℝ) (F : Sp N → Tgt m) (z : Sp N) : Tgt m :=
  if g z ≤ z 0 then F z else F (refl g z)

/-- Its gradient. -/
noncomputable def reflGrad (g : Sp N → ℝ) (F : Sp N → Tgt m) (G : Sp N → Mat m N) (z : Sp N) :
    Mat m N :=
  if g z ≤ z 0 then G z else (G (refl g z)).comp (fderiv ℝ (refl g) z)

theorem reflFun_eq_comp (hg0 : ∀ z, g z = g (update z 0 0)) (F : Sp N → Tgt m) {z : Sp N}
    (hz : z 0 ≤ g z) : reflFun g F z = F (refl g z) := by
  unfold reflFun
  split_ifs with h
  · rw [refl_of_graph (le_antisymm hz h)]
  · rfl

/-- The reflected function of a function Lipschitz on bounded sets is Lipschitz on balls. -/
theorem lipschitzOnWith_reflFun (hg : LipschitzWith K g) (hg0 : ∀ z, g z = g (update z 0 0))
    {F : Sp N → Tgt m} {C : ℝ≥0} {B : Set (Sp N)} (hBc : Convex ℝ B)
    (hF : LipschitzOnWith C F (B ∪ refl g '' B)) :
    LipschitzOnWith (C * (2 * K + 1)) (reflFun g F) B := by
  have hL1 : (1 : ℝ) ≤ 2 * K + 1 := by have : (0 : ℝ) ≤ K := K.2; linarith
  have hFR : LipschitzOnWith (C * (2 * K + 1)) (fun z => F (refl g z)) B :=
    hF.comp ((lipschitzWith_refl hg).lipschitzOnWith) (fun z hz => Or.inr ⟨z, hz, rfl⟩)
  have hFB : LipschitzOnWith (C * (2 * K + 1)) F B :=
    (hF.mono subset_union_left).weaken (by
      rw [← NNReal.coe_le_coe]; push_cast; nlinarith [C.2])
  -- the mixed case
  have hmix : ∀ x ∈ B, ∀ y ∈ B, g x ≤ x 0 → y 0 < g y →
      dist (reflFun g F x) (reflFun g F y) ≤ C * (2 * K + 1) * dist x y := by
    intro x hx y hy hxg hyg
    set φ : ℝ → ℝ := fun t => (x + t • (y - x)) 0 - g (x + t • (y - x))
    have hφc : ContinuousOn φ (Icc 0 1) := by
      have hseg : Continuous fun t : ℝ => x + t • (y - x) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (((continuous_apply 0).comp hseg).sub (hg.continuous.comp hseg)).continuousOn
    have h0 : 0 ≤ φ 0 := by simp [φ]; linarith
    have h1 : φ 1 ≤ 0 := by simp [φ]; linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one hφc ⟨h1, h0⟩
    set b := x + t • (y - x)
    have hbB : b ∈ B := by
      have : b = (1 - t) • x + t • y := by simp only [b, smul_sub, sub_smul, one_smul]; abel
      rw [this]; exact hBc hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hbg : b 0 = g b := by simp only [φ] at hφt; linarith
    have hxb : dist x b = t * dist x y := by
      rw [dist_eq_norm, show x - b = t • (x - y) by simp only [b, smul_sub]; abel, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1, dist_eq_norm]
    have hby : dist b y = (1 - t) * dist x y := by
      rw [dist_eq_norm, show b - y = (1 - t) • (x - y) by
        simp only [b, smul_sub, sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2]), dist_eq_norm]
    have hWx : reflFun g F x = F x := by simp [reflFun, hxg]
    have hWy : reflFun g F y = F (refl g y) := reflFun_eq_comp hg0 F hyg.le
    have hWb : F b = F (refl g b) := by rw [refl_of_graph hbg]
    rw [hWx, hWy]
    calc dist (F x) (F (refl g y)) ≤ dist (F x) (F b) + dist (F (refl g b)) (F (refl g y)) := by
          rw [← hWb]; exact dist_triangle _ _ _
      _ ≤ C * (2 * K + 1) * dist x b + C * (2 * K + 1) * dist b y :=
          add_le_add (hFB.dist_le_mul x hx b hbB) (hFR.dist_le_mul b hbB y hy)
      _ = C * (2 * K + 1) * dist x y := by rw [hxb, hby]; ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  by_cases hxg : g x ≤ x 0 <;> by_cases hyg : g y ≤ y 0
  · simp only [reflFun, hxg, hyg, if_true]; exact hFB.dist_le_mul x hx y hy
  · push Not at hyg; exact hmix x hx y hy hxg hyg
  · push Not at hxg; rw [dist_comm, dist_comm x]; exact hmix y hy x hx hyg hxg
  · push Not at hxg hyg
    rw [reflFun_eq_comp hg0 F hxg.le, reflFun_eq_comp hg0 F hyg.le]
    exact hFR.dist_le_mul x hx y hy

/-- **Weak gradient of the reflection of a `C¹` function.** -/
theorem hasWeakGrad_reflFun_of_contDiff (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0)) {F : Sp N → Tgt m} (hF : ContDiff ℝ 1 F) :
    HasWeakGrad univ (reflFun g F) (reflGrad g F (fderiv ℝ F)) := by
  intro ψ hψ hcs _ v
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_ball 0
  set B := ball (0 : Sp N) R
  have hBb : Bornology.IsBounded (B ∪ refl g '' B) :=
    isBounded_ball.union ((lipschitzWith_refl hg).isBounded_image isBounded_ball)
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_of_contDiff_of_isBounded hF hBb
  have hW := lipschitzOnWith_reflFun hg hg0 (convex_ball 0 R) hC
  obtain ⟨H, hH, hHeq⟩ := hW.extend_pi
  have hweak := LipschitzWith.hasWeakGrad hH univ ψ hψ hcs (subset_univ _) v
  have hl : ∫ y, fderiv ℝ ψ y v • reflFun g F y = ∫ y, fderiv ℝ ψ y v • H y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · show fderiv ℝ ψ y v • reflFun g F y = fderiv ℝ ψ y v • H y
      rw [hHeq (hR hy)]
    · simp [fderiv_eq_zero_of_notMem_tsupport hy]
  have hdiff := (lipschitzWith_refl hg).ae_differentiableAt (μ := volume)
  have hgr : ∀ᵐ y ∂(volume : Measure (Sp N)), y ∉ {z : Sp N | z 0 = g z} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_graph_eq_zero hg hg0)
  have hr : ∫ y, ψ y • reflGrad g F (fderiv ℝ F) y v = ∫ y, ψ y • fderiv ℝ H y v := by
    refine integral_congr_ae ?_
    filter_upwards [hdiff, hgr] with y hy hyg
    by_cases hyK : y ∈ tsupport ψ
    · have hloc : reflFun g F =ᶠ[𝓝 y] H := by
        filter_upwards [isOpen_ball.mem_nhds (hR hyK)] with z hz using hHeq hz
      show ψ y • reflGrad g F (fderiv ℝ F) y v = ψ y • fderiv ℝ H y v
      rw [← hloc.fderiv_eq]
      rcases lt_or_gt_of_ne (fun h : y 0 = g y => hyg h) with h | h
      · -- below the graph
        have hloc' : reflFun g F =ᶠ[𝓝 y] F ∘ refl g := by
          have hopen : IsOpen {z : Sp N | z 0 < g z} :=
            isOpen_lt (continuous_apply 0) hg.continuous
          filter_upwards [hopen.mem_nhds h] with z hz using reflFun_eq_comp hg0 F hz.le
        rw [hloc'.fderiv_eq, fderiv_comp y ((hF.differentiable one_ne_zero) _) hy]
        simp [reflGrad, not_le.2 h]
      · -- above the graph
        have hloc' : reflFun g F =ᶠ[𝓝 y] F := by
          have hopen : IsOpen {z : Sp N | g z < z 0} :=
            isOpen_lt hg.continuous (continuous_apply 0)
          filter_upwards [hopen.mem_nhds h] with z hz
          simp [reflFun, hz.le]
        rw [hloc'.fderiv_eq]
        simp [reflGrad, h.le]
    · simp [image_eq_zero_of_notMem_tsupport hyK]
  rw [hl, hr, hweak]

theorem g_add_single (hg0 : ∀ z, g z = g (update z 0 0)) (z : Sp N) (c : ℝ) :
    g (z + c • Pi.single 0 1) = g z := by
  rw [hg0, hg0 z]; congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]

/-- Pointwise splitting of `T(y) (reflFun g F y)`. -/
theorem clm_reflFun_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Sp N → Tgt m →L[ℝ] E) (F : Sp N → Tgt m) (y : Sp N) :
    T y (reflFun g F y) = {z : Sp N | g z ≤ z 0}.indicator T y (F y) +
      {z : Sp N | g z ≤ z 0}ᶜ.indicator T y (F (refl g y)) := by
  by_cases h : g y ≤ y 0
  · simp [reflFun, h, indicator_of_mem (show y ∈ {z : Sp N | g z ≤ z 0} from h)]
  · simp [reflFun, h, indicator_of_mem (show y ∈ {z : Sp N | g z ≤ z 0}ᶜ from h)]

theorem smul_reflGrad_eq (ψ : Sp N → ℝ) (F : Sp N → Tgt m) (G : Sp N → Mat m N) (v : Sp N)
    (y : Sp N) :
    ψ y • reflGrad g F G y v =
      {z : Sp N | g z ≤ z 0}.indicator
        (fun y => ψ y • ContinuousLinearMap.apply ℝ (Tgt m) v) y (G y) +
      {z : Sp N | g z ≤ z 0}ᶜ.indicator
        (fun y => ψ y • ContinuousLinearMap.apply ℝ (Tgt m) (fderiv ℝ (refl g) y v)) y
          (G (refl g y)) := by
  by_cases h : g y ≤ y 0
  · rw [indicator_of_mem (show y ∈ {z : Sp N | g z ≤ z 0} from h),
      indicator_of_notMem (show y ∉ {z : Sp N | g z ≤ z 0}ᶜ from fun h' => h' h)]
    simp [reflGrad, h]
  · rw [indicator_of_notMem (show y ∉ {z : Sp N | g z ≤ z 0} from h),
      indicator_of_mem (show y ∈ {z : Sp N | g z ≤ z 0}ᶜ from h)]
    simp [reflGrad, h]

theorem measurableSet_Dplus (hg : LipschitzWith K g) : MeasurableSet (Dplus g) :=
  (isOpen_lt hg.continuous (continuous_apply 0)).measurableSet

theorem measurableSet_Dminus (hg : LipschitzWith K g) : MeasurableSet (Dminus g) :=
  (isOpen_lt (continuous_apply 0) hg.continuous).measurableSet

/-- A function defined by cases on `{g ≤ z₀}` is a.e. the sum of the indicators on `D^±`. -/
theorem ite_ae_eq_indicator_add (hg : LipschitzWith K g) (hg0 : ∀ z, g z = g (update z 0 0))
    {E : Type*} [NormedAddCommGroup E] (a b : Sp N → E) :
    (fun z => if g z ≤ z 0 then a z else b z) =ᵐ[volume]
      (Dplus g).indicator a + (Dminus g).indicator b := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_graph_eq_zero hg hg0)] with z hz
  rcases lt_or_gt_of_ne (fun h : z 0 = g z => hz h) with h | h
  · have h1 : z ∉ Dplus g := fun h' => absurd (lt_trans h' h) (lt_irrefl _)
    simp [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem (show z ∈ Dminus g from h),
      not_le.2 h]
  · have h1 : z ∉ Dminus g := fun h' => absurd (lt_trans h' h) (lt_irrefl _)
    simp [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem (show z ∈ Dplus g from h), h.le]

theorem memLp_ite_and_le (hg : LipschitzWith K g) (hg0 : ∀ z, g z = g (update z 0 0))
    {E : Type*} [NormedAddCommGroup E] {a b : Sp N → E} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (ha : MemLp a p (volume.restrict (Dplus g))) (hb : MemLp b p (volume.restrict (Dminus g))) :
    MemLp (fun z => if g z ≤ z 0 then a z else b z) p volume ∧
      eLpNorm (fun z => if g z ≤ z 0 then a z else b z) p volume ≤
        eLpNorm a p (volume.restrict (Dplus g)) + eLpNorm b p (volume.restrict (Dminus g)) := by
  have hae := ite_ae_eq_indicator_add hg hg0 a b
  have hA : MemLp ((Dplus g).indicator a) p volume :=
    (memLp_indicator_iff_restrict (measurableSet_Dplus hg)).2 ha
  have hB : MemLp ((Dminus g).indicator b) p volume :=
    (memLp_indicator_iff_restrict (measurableSet_Dminus hg)).2 hb
  refine ⟨(hA.add hB).ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_add_le hA.1 hB.1 hp1).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Dplus hg),
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Dminus hg)]

theorem norm_indicator_clm_le {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (S : Set (Sp N)) (T : Sp N → F' →L[ℝ] G')
    {C : ℝ} (hT : ∀ y, ‖T y‖ ≤ C) (y : Sp N) : ‖S.indicator T y‖ ≤ C := by
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]; exact hT y
  · rw [indicator_of_notMem hy, norm_zero]; exact (norm_nonneg _).trans (hT y)

theorem indicator_clm_eq_zero {F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {K₀ : Set (Sp N)} (S : Set (Sp N))
    (T : Sp N → F' →L[ℝ] G') (hT : ∀ y ∉ K₀, T y = 0) (y : Sp N) (hy : y ∉ K₀) :
    S.indicator T y = 0 := by
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS, hT y hy]
  · rw [indicator_of_notMem hyS]

/-- Shifted mollifications converge in `Lᵖ`. -/
theorem tendsto_shift_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (hq : 1 ≤ q) {F : Sp N → E} (hF : MemLp F (ENNReal.ofReal q) volume)
    {η : ℕ → ContDiffBump (0 : Sp N)} (hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0))
    {a : ℕ → Sp N} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => ((η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] F) (z + a n)) - F) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have h1 := tendsto_eLpNorm_bump_convolution_sub hq hF hη
  have h2 := (tendsto_eLpNorm_translate_sub hq hF).comp ha
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => ?_
  set cn := (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hcn : Continuous cn := (η n).hasCompactSupport_normed.continuous_convolution_left _
    (η n).continuous_normed (hF.locallyIntegrable hp1)
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) (a n)
  have e : (fun z => cn (z + a n)) - F = (fun z => (cn - F) (z + a n)) +
      fun z => F (z + a n) - F z := by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; abel
  have hm1 : AEStronglyMeasurable (fun z => (cn - F) (z + a n)) volume :=
    (hcn.aestronglyMeasurable.sub hF.1).comp_measurePreserving hmp
  have hm2 : AEStronglyMeasurable (fun z => F (z + a n) - F z) volume :=
    (hF.1.comp_measurePreserving hmp).sub hF.1
  rw [e]
  refine (eLpNorm_add_le hm1 hm2 hp1).trans (le_of_eq ?_)
  exact congrArg₂ (· + ·) (eLpNorm_comp_measurePreserving (hcn.aestronglyMeasurable.sub hF.1) hmp)
    rfl

/-- The weak gradient of the reflection of `u ∈ W^{1,p}(D⁺)`: by approximation with
`uₙ(z) = (ηₙ ⋆ 𝟙_{D⁺}u)(z + tₙ e₀)`, smooth near `cl D⁺` with gradient `(ηₙ ⋆ 𝟙_{D⁺}∇u)(z + tₙ e₀)`. -/
theorem hasWeakGrad_reflFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0)) (u : W1p N m p (Dplus g)) :
    HasWeakGrad univ (reflFun g u.toFun) (reflGrad g u.toFun u.grad) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set q := p.toReal
  have hq : 1 ≤ q := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [hpq]; exact hp1
  have hDp := measurableSet_Dplus hg
  set ut : Sp N → Tgt m := (Dplus g).indicator u.toFun
  set gt : Sp N → Mat m N := (Dplus g).indicator u.grad
  have hut : MemLp ut (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := u.toFun) hDp).2 u.memLp
  have hgt : MemLp gt (ENNReal.ofReal q) volume := by
    rw [hpq]; exact (memLp_indicator_iff_restrict (f := u.grad) hDp).2 u.memLp_grad
  have hul : LocallyIntegrable ut volume := hut.locallyIntegrable hp1'
  have hgl : LocallyIntegrable gt volume := hgt.locallyIntegrable hp1'
  have hweakD : HasWeakGrad (Dplus g) ut gt := u.weak.indicator
  set e₀ : Sp N := Pi.single 0 1
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht : ∀ n, 0 < t n := fun n => by positivity
  have hK1 : (0 : ℝ) < K + 1 := by have : (0 : ℝ) ≤ K := K.2; linarith
  set δ : ℕ → ℝ := fun n => t n / (4 * (K + 1))
  have hδ : ∀ n, 0 < δ n := fun n => div_pos (ht n) (by positivity)
  set η : ℕ → ContDiffBump (0 : Sp N) := fun n => halfBump (hδ n)
  have hrOut : ∀ n, (η n).rOut = δ n := fun n => rfl
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδlim : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    simp only [hrOut, δ]; simpa using htlim.div_const (4 * (K + 1))
  set c : ℕ → Sp N → Tgt m := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ut
  set d : ℕ → Sp N → Mat m N := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt
  set un : ℕ → Sp N → Tgt m := fun n z => c n (z + t n • e₀)
  set vn : ℕ → Sp N → Mat m N := fun n z => d n (z + t n • e₀)
  have hc : ∀ n, ContDiff ℝ 1 (c n) := fun n =>
    (η n).hasCompactSupport_normed.contDiff_convolution_left _ (η n).contDiff_normed hul
  have hun : ∀ n, ContDiff ℝ 1 (un n) := fun n =>
    (hc n).comp (contDiff_id.add contDiff_const)
  have hdc : ∀ n, Continuous (d n) := fun n =>
    (η n).hasCompactSupport_normed.continuous_convolution_left _ (η n).continuous_normed hgl
  have hvnc : ∀ n, Continuous (vn n) := fun n =>
    (hdc n).comp (continuous_id.add continuous_const)
  -- the derivative of `uₙ` on `{g ≤ z₀}`
  have hder : ∀ n, ∀ z : Sp N, g z ≤ z 0 → fderiv ℝ (un n) z = vn n z := by
    intro n z hz
    have hball : closedBall (z + t n • e₀) (η n).rOut ⊆ Dplus g := by
      intro y hy
      rw [mem_closedBall, hrOut] at hy
      have h0 : |y 0 - (z + t n • e₀) 0| ≤ δ n := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist y _ 0).trans hy
      have hgy : g y ≤ g (z + t n • e₀) + K * δ n :=
        by have := hg.dist_le_mul y (z + t n • e₀)
           rw [Real.dist_eq] at this
           have := le_abs_self (g y - g (z + t n • e₀))
           nlinarith [mul_le_mul_of_nonneg_left hy K.2]
      rw [g_add_single hg0] at hgy
      have hz0 : (z + t n • e₀) 0 = z 0 + t n := by simp [e₀]
      rw [hz0] at h0
      have hδt : (K + 1) * δ n < t n := by
        simp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [ht n]
      show g y < y 0
      have := (abs_le.1 h0).1
      nlinarith
    rw [show un n = fun z => c n (z + t n • e₀) from rfl, fderiv_comp_add_right]
    exact fderiv_convolution_eq_convolution_grad_local (φg := (ut, gt)) hul hgl hweakD (η n) hball
  have hae : Tendsto (fun n => t n • e₀) atTop (𝓝 0) := by
    simpa using htlim.smul_const e₀
  have hconvu : Tendsto (fun n => eLpNorm (un n - ut) (ENNReal.ofReal q) volume) atTop (𝓝 0) :=
    tendsto_shift_conv hq hut hδlim hae
  have hconvv : Tendsto (fun n => eLpNorm (vn n - gt) (ENNReal.ofReal q) volume) atTop (𝓝 0) :=
    tendsto_shift_conv hq hgt hδlim hae
  -- the identity for `uₙ`
  intro ψ hψ hcs _ v
  set A : Set (Sp N) := {z | g z ≤ z 0}
  have hAm : MeasurableSet A := (isClosed_le hg.continuous (continuous_apply 0)).measurableSet
  have hid : ∀ n, ∫ y, fderiv ℝ ψ y v • reflFun g (un n) y =
      -∫ y, ψ y • reflGrad g (un n) (vn n) y v := by
    intro n
    rw [hasWeakGrad_reflFun_of_contDiff hg hg0 (hun n) ψ hψ hcs (subset_univ _) v]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ψ y • reflGrad g (un n) (fderiv ℝ (un n)) y v = ψ y • reflGrad g (un n) (vn n) y v
    by_cases hy : g y ≤ y 0
    · simp only [reflGrad, hy, if_true]; rw [hder n y hy]
    · have hRy : g (refl g y) ≤ refl g y 0 :=
        (refl_mem_Dplus hg0 (show y ∈ Dminus g from lt_of_not_ge hy)).le
      simp only [reflGrad, hy, if_false]; rw [hder n _ hRy]
  -- the operators
  have hψdc : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C₁, hC₁⟩ := hψdc.bounded_above_of_compact_support (hcs.fderiv_apply (𝕜 := ℝ) v)
  obtain ⟨C₂, hC₂⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  set L : ℝ := 2 * K + 1
  have hL0 : 0 ≤ L := by have : (0 : ℝ) ≤ K := K.2; simp only [L]; linarith
  have hDR : ∀ z, ‖fderiv ℝ (refl g) z‖ ≤ L := fun z => by
    have := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_refl hg) (x₀ := z)
    simpa [L] using this
  set T₁ : Sp N → Tgt m →L[ℝ] Tgt m := fun y => fderiv ℝ ψ y v • ContinuousLinearMap.id ℝ (Tgt m)
  have hT₁b : ∀ y, ‖T₁ y‖ ≤ C₁ := fun y => by
    show ‖fderiv ℝ ψ y v • ContinuousLinearMap.id ℝ (Tgt m)‖ ≤ C₁
    rw [norm_smul]
    exact (mul_le_mul (hC₁ y) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) ((norm_nonneg _).trans (hC₁ y))).trans_eq (mul_one _)
  have hT₁m : AEStronglyMeasurable T₁ volume := (hψdc.smul continuous_const).aestronglyMeasurable
  set S₁ : Sp N → Mat m N →L[ℝ] Tgt m := fun y => ψ y • ContinuousLinearMap.apply ℝ (Tgt m) v
  set S₂ : Sp N → Mat m N →L[ℝ] Tgt m := fun y =>
    ψ y • ContinuousLinearMap.apply ℝ (Tgt m) (fderiv ℝ (refl g) y v)
  have hS₁b : ∀ y, ‖S₁ y‖ ≤ C₂ * (L * ‖v‖) := fun y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => ?_
    show ‖ψ y • B v‖ ≤ C₂ * (L * ‖v‖) * ‖B‖
    rw [norm_smul]
    calc ‖ψ y‖ * ‖B v‖ ≤ C₂ * (‖B‖ * (L * ‖v‖)) := by
          refine mul_le_mul (hC₂ y) ((B.le_opNorm v).trans ?_) (norm_nonneg _) hC₂0
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
            (by have : (0 : ℝ) ≤ K := K.2; simp only [L]; linarith)) (norm_nonneg _)
      _ = C₂ * (L * ‖v‖) * ‖B‖ := by ring
  have hS₂b : ∀ y, ‖S₂ y‖ ≤ C₂ * (L * ‖v‖) := fun y => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => ?_
    show ‖ψ y • B (fderiv ℝ (refl g) y v)‖ ≤ C₂ * (L * ‖v‖) * ‖B‖
    rw [norm_smul]
    calc ‖ψ y‖ * ‖B (fderiv ℝ (refl g) y v)‖ ≤ C₂ * (‖B‖ * (L * ‖v‖)) := by
          refine mul_le_mul (hC₂ y) ((B.le_opNorm _).trans ?_) (norm_nonneg _) hC₂0
          exact mul_le_mul_of_nonneg_left (((fderiv ℝ (refl g) y).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hDR y) (norm_nonneg _))) (norm_nonneg _)
      _ = C₂ * (L * ‖v‖) * ‖B‖ := by ring
  have hS₁m : AEStronglyMeasurable S₁ volume :=
    (hψ.continuous.smul continuous_const).aestronglyMeasurable
  have hS₂m : AEStronglyMeasurable S₂ volume := by
    refine (hψ.continuous.aestronglyMeasurable).smul ?_
    exact (ContinuousLinearMap.apply ℝ (Tgt m)).continuous.comp_aestronglyMeasurable
      (measurable_fderiv_apply_const ℝ (refl g) v).aestronglyMeasurable
  set K₀ := tsupport ψ
  have hK₀ : IsCompact K₀ := hcs
  have hid0 : BiLipOn (fun z : Sp N => z) K₀ 1 := fun x _ y _ => ⟨by simp, by simp⟩
  have hRK := biLipOn_refl hg hg0 K₀
  -- indicators of the operators
  have hT₁0 : ∀ y ∉ K₀, T₁ y = 0 := fun y hy => by
    simp [T₁, fderiv_eq_zero_of_notMem_tsupport hy]
  have hS₁0 : ∀ y ∉ K₀, S₁ y = 0 := fun y hy => by
    simp [S₁, image_eq_zero_of_notMem_tsupport hy]
  have hS₂0 : ∀ y ∉ K₀, S₂ y = 0 := fun y hy => by
    simp [S₂, image_eq_zero_of_notMem_tsupport hy]
  -- the four limits
  have hmem_un := eventually_memLp_of_tendsto (fun n => (hun n).continuous.aestronglyMeasurable)
    hut hconvu
  have hmem_vn := eventually_memLp_of_tendsto (fun n => (hvnc n).aestronglyMeasurable) hgt hconvv
  have l1 := tendsto_integral_clm_comp hK₀ hid0 zero_le_one (hT₁m.indicator hAm)
    (norm_indicator_clm_le A T₁ hT₁b) (indicator_clm_eq_zero A T₁ hT₁0) hq
    (fun n => (hun n).continuous.aestronglyMeasurable) hmem_un hut hconvu
  have l2 := tendsto_integral_clm_comp hK₀ hRK hL0 (hT₁m.indicator hAm.compl)
    (norm_indicator_clm_le Aᶜ T₁ hT₁b) (indicator_clm_eq_zero Aᶜ T₁ hT₁0) hq
    (fun n => (hun n).continuous.aestronglyMeasurable) hmem_un hut hconvu
  have l3 := tendsto_integral_clm_comp hK₀ hid0 zero_le_one (hS₁m.indicator hAm)
    (norm_indicator_clm_le A S₁ hS₁b) (indicator_clm_eq_zero A S₁ hS₁0) hq
    (fun n => (hvnc n).aestronglyMeasurable) hmem_vn hgt hconvv
  have l4 := tendsto_integral_clm_comp hK₀ hRK hL0 (hS₂m.indicator hAm.compl)
    (norm_indicator_clm_le Aᶜ S₂ hS₂b) (indicator_clm_eq_zero Aᶜ S₂ hS₂0) hq
    (fun n => (hvnc n).aestronglyMeasurable) hmem_vn hgt hconvv
  have key : ∀ P : Sp N → Tgt m, MemLp P (ENNReal.ofReal q) volume →
      ∫ y, fderiv ℝ ψ y v • reflFun g P y =
        (∫ y, A.indicator T₁ y (P y)) + ∫ y, Aᶜ.indicator T₁ y (P (refl g y)) := by
    intro P hP
    rw [← integral_add (integrable_clm_comp hK₀ hid0 zero_le_one (hT₁m.indicator hAm)
      (norm_indicator_clm_le A T₁ hT₁b) (indicator_clm_eq_zero A T₁ hT₁0) hq hP)
      (integrable_clm_comp hK₀ hRK hL0 (hT₁m.indicator hAm.compl)
      (norm_indicator_clm_le Aᶜ T₁ hT₁b) (indicator_clm_eq_zero Aᶜ T₁ hT₁0) hq hP)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact clm_reflFun_eq T₁ P y
  have keyG : ∀ (P : Sp N → Tgt m) (G : Sp N → Mat m N), MemLp G (ENNReal.ofReal q) volume →
      ∫ y, ψ y • reflGrad g P G y v =
        (∫ y, A.indicator S₁ y (G y)) + ∫ y, Aᶜ.indicator S₂ y (G (refl g y)) := by
    intro P G hG
    rw [← integral_add (integrable_clm_comp hK₀ hid0 zero_le_one (hS₁m.indicator hAm)
      (norm_indicator_clm_le A S₁ hS₁b) (indicator_clm_eq_zero A S₁ hS₁0) hq hG)
      (integrable_clm_comp hK₀ hRK hL0 (hS₂m.indicator hAm.compl)
      (norm_indicator_clm_le Aᶜ S₂ hS₂b) (indicator_clm_eq_zero Aᶜ S₂ hS₂0) hq hG)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact smul_reflGrad_eq ψ P G v y
  have hLim : Tendsto (fun n => ∫ y, fderiv ℝ ψ y v • reflFun g (un n) y) atTop
      (𝓝 ((∫ y, A.indicator T₁ y (ut y)) + ∫ y, Aᶜ.indicator T₁ y (ut (refl g y)))) :=
    (l1.add l2).congr' (hmem_un.mono fun n hn => (key _ hn).symm)
  have hRim : Tendsto (fun n => -∫ y, ψ y • reflGrad g (un n) (vn n) y v) atTop
      (𝓝 (-((∫ y, A.indicator S₁ y (gt y)) + ∫ y, Aᶜ.indicator S₂ y (gt (refl g y))))) :=
    ((l3.add l4).congr' (hmem_vn.mono fun n hn => (keyG (un n) _ hn).symm)).neg
  have heq := tendsto_nhds_unique hLim (hRim.congr fun n => (hid n).symm)
  have hgraph : ∀ᵐ y ∂(volume : Measure (Sp N)), y 0 ≠ g y := by
    rw [ae_iff]; simpa using volume_graph_eq_zero hg hg0
  have hR1 : ∀ y, y 0 ≠ g y → reflFun g ut y = reflFun g u.toFun y := by
    intro y hy
    unfold reflFun
    split_ifs with h
    · exact indicator_of_mem (show y ∈ Dplus g from lt_of_le_of_ne h (Ne.symm hy)) _
    · exact indicator_of_mem (refl_mem_Dplus hg0 (show y ∈ Dminus g from lt_of_not_ge h)) _
  have hR2 : ∀ y, y 0 ≠ g y → reflGrad g ut gt y = reflGrad g u.toFun u.grad y := by
    intro y hy
    unfold reflGrad
    split_ifs with h
    · exact indicator_of_mem (show y ∈ Dplus g from lt_of_le_of_ne h (Ne.symm hy)) _
    · rw [show gt (refl g y) = u.grad (refl g y) from
        indicator_of_mem (refl_mem_Dplus hg0 (show y ∈ Dminus g from lt_of_not_ge h)) _]
  calc ∫ y, fderiv ℝ ψ y v • reflFun g u.toFun y = ∫ y, fderiv ℝ ψ y v • reflFun g ut y :=
        integral_congr_ae (hgraph.mono fun y hy => by simp only [hR1 y hy])
    _ = _ := by rw [key ut hut, heq, ← keyG ut gt hgt]
    _ = -∫ y, ψ y • reflGrad g u.toFun u.grad y v := by
        congr 1
        exact integral_congr_ae (hgraph.mono fun y hy => by simp only [hR2 y hy])

/-- **Extension across a Lipschitz graph by reflection**: `u ∈ W^{1,p}(D⁺)` extends to
`w = reflFun g u ∈ W^{1,p}(ℝᴺ)`, with `‖w‖ ≤ (1 + L^{N/p})‖u‖` and `‖∇w‖ ≤ (1 + L^{1+N/p})‖∇u‖`,
`L = 2K + 1`. -/
theorem reflect_W1p {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0)) (u : W1p N m p (Dplus g)) :
    ∃ w : W1p N m p univ, (∀ z, w.toFun z = reflFun g u.toFun z) ∧
      eLpNorm w.toFun p volume ≤ (1 + ENNReal.ofReal (2 * K + 1) ^ (N / p.toReal)) *
        eLpNorm u.toFun p (volume.restrict (Dplus g)) ∧
      eLpNorm w.grad p volume ≤ (1 + ENNReal.ofReal (2 * K + 1) ^ (1 + N / p.toReal)) *
        eLpNorm u.grad p (volume.restrict (Dplus g)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set q := p.toReal
  have hq : 1 ≤ q := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  set L : ℝ := 2 * K + 1
  have hL1 : 1 ≤ L := by have : (0 : ℝ) ≤ K := K.2; simp only [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hR := biLipOn_refl hg hg0 (Dminus g)
  have hDm := measurableSet_Dminus hg
  have hDp := measurableSet_Dplus hg
  have himg := refl_image_Dminus hg0
  have hum : AEStronglyMeasurable u.toFun (volume.restrict (refl g '' Dminus g)) := by
    rw [himg]; exact u.memLp.1
  have hgm : AEStronglyMeasurable u.grad (volume.restrict (refl g '' Dminus g)) := by
    rw [himg]; exact u.memLp_grad.1
  -- the function
  have hfR : eLpNorm (fun z => u.toFun (refl g z)) p (volume.restrict (Dminus g)) ≤
      ENNReal.ofReal L ^ (N / q) * eLpNorm u.toFun p (volume.restrict (Dplus g)) := by
    have h := hR.eLpNorm_comp_le hL0 hDm hum hp0 hp
    rwa [himg] at h
  have hfRm : MemLp (fun z => u.toFun (refl g z)) p (volume.restrict (Dminus g)) :=
    ⟨hR.aestronglyMeasurable_comp hL0 hDm hum, lt_of_le_of_lt hfR
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        u.memLp.2)⟩
  obtain ⟨hw1, hw2⟩ := memLp_ite_and_le hg hg0 hp1 u.memLp hfRm
  -- the gradient
  have hDR : ∀ z, ‖fderiv ℝ (refl g) z‖ ≤ L := fun z => by
    have := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_refl hg) (x₀ := z)
    simpa [L] using this
  set GR : Sp N → Mat m N := fun z => (u.grad (refl g z)).comp (fderiv ℝ (refl g) z)
  have hgR0 : eLpNorm (fun z => u.grad (refl g z)) p (volume.restrict (Dminus g)) ≤
      ENNReal.ofReal L ^ (N / q) * eLpNorm u.grad p (volume.restrict (Dplus g)) := by
    have h := hR.eLpNorm_comp_le hL0 hDm hgm hp0 hp
    rwa [himg] at h
  have hGRm : AEStronglyMeasurable GR (volume.restrict (Dminus g)) :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable
      ((hR.aestronglyMeasurable_comp hL0 hDm hgm).prodMk
        (measurable_fderiv ℝ (refl g)).aestronglyMeasurable)
  have hgR : eLpNorm GR p (volume.restrict (Dminus g)) ≤
      ENNReal.ofReal L ^ (1 + N / q) * eLpNorm u.grad p (volume.restrict (Dplus g)) := by
    have h : eLpNorm GR p (volume.restrict (Dminus g)) ≤
        Real.toNNReal L • eLpNorm (fun z => u.grad (refl g z)) p (volume.restrict (Dminus g)) := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => ?_) p
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, Real.coe_toNNReal L hL0]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hDR z) (norm_nonneg _))
    refine h.trans ?_
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.rpow_add _ _
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top, ENNReal.rpow_one, mul_assoc]
    exact mul_le_mul' (le_of_eq rfl) hgR0
  have hGRL : MemLp GR p (volume.restrict (Dminus g)) :=
    ⟨hGRm, lt_of_le_of_lt hgR (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) u.memLp_grad.2)⟩
  obtain ⟨hG1, hG2⟩ := memLp_ite_and_le hg hg0 hp1 u.memLp_grad hGRL
  refine ⟨⟨reflFun g u.toFun, reflGrad g u.toFun u.grad, by rw [Measure.restrict_univ]; exact hw1,
    by rw [Measure.restrict_univ]; exact hG1, hasWeakGrad_reflFun hp hg hg0 u⟩, fun z => rfl, ?_, ?_⟩
  · refine hw2.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hfR
  · refine hG2.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hgR

end Refl

end StochHomog
