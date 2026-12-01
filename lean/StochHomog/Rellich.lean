import StochHomog.WeakCompact
import Homogenization.DensityHaff

/-!
# The Rellich–Kondrachov theorem

* `eLpNorm_sub_const_cube_le`: Poincaré–Wirtinger inequality on a cube for `W^{1,p}`-functions of
  `ℝᴺ` (from the double-integral inequality `exists_center_pw` of `LpDiff.lean`);
* `rellich_W1p0`: a sequence bounded in `W^{1,p}_0(Q_R)` has a subsequence converging in
  `Lᵖ(ℝᴺ)`: the piecewise constant approximations on the grid of side `s` are `O(s)`-close
  (Poincaré–Wirtinger on each cell) and range in a compact subset of a finite-dimensional
  subspace of `Lᵖ`, hence the sequence is totally bounded in the complete space `Lᵖ`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- **Poincaré–Wirtinger inequality on a cube** for `w ∈ W^{1,p}(ℝᴺ)`:
`‖w - c‖_{Lᵖ(Q_s(x₀))} ≤ s 2^{N/p} ‖∇w‖_{Lᵖ(Q_s(x₀))}` for some constant `c`. -/
theorem eLpNorm_sub_const_cube_le [NeZero N] {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad univ φ g) {s : ℝ} (hs : 0 < s)
    (x₀ : Sp N) :
    ∃ c : Tgt m, eLpNorm (fun w => φ w - c) (ENNReal.ofReal p) (volume.restrict (cube s x₀)) ≤
      ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (cube s x₀)) := by
  set φ' := hφ.1.mk φ
  have hφ'm : Measurable φ' := hφ.1.stronglyMeasurable_mk.measurable
  have hφφ' : φ =ᵐ[volume] φ' := hφ.1.ae_eq_mk
  obtain ⟨c, hc⟩ := exists_center_pw hp hφ'm (hφ.ae_eq hφφ') hg (HasWeakGrad.congr_ae_left hweak hφφ') hs
    one_pos (x₀ := x₀) (fun _ _ => subset_univ _) 0
  refine ⟨c, ?_⟩
  simp only [ContinuousLinearMap.zero_apply, sub_zero] at hc
  have hp0 : 0 < p := by linarith
  set V := volume (cube s x₀)
  have hV0 : V ≠ 0 := volume_cube_ne_zero' hs x₀
  have hVt : V ≠ ⊤ := volume_cube_ne_top s x₀
  simp only [avgM, eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, smul_eq_mul] at hc
  set k := V⁻¹ ^ (1 / ENNReal.ofReal p).toReal
  have hk0 : k ≠ 0 := by
    simp only [k]; exact (ENNReal.rpow_pos (ENNReal.inv_pos.2 hVt) (ENNReal.inv_ne_top.2 hV0)).ne'
  have hkt : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.2 hV0)
  have hφ'r : (fun w => φ' w - c) =ᵐ[volume.restrict (cube s x₀)] fun w => φ w - c :=
    ae_restrict_of_ae (hφφ'.mono fun w hw => by simp [hw])
  rw [eLpNorm_congr_ae hφ'r] at hc
  have h := hc
  rw [show ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / p) *
      (k * eLpNorm (fun w => g w) (ENNReal.ofReal p) (volume.restrict (cube s x₀))) =
      k * (ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (cube s x₀))) by ring] at h
  exact (ENNReal.mul_le_mul_iff_right hk0 hkt).1 h

theorem eLpNorm_ofReal_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) (f : α → E) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := p.toNNReal)
    (by simpa using hp)
  rwa [Real.coe_toNNReal _ hp.le] at h

/-- Poincaré–Wirtinger on a cube, integral form. -/
theorem lintegral_sub_const_cube_le [NeZero N] {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad univ φ g) {s : ℝ} (hs : 0 < s)
    (x₀ : Sp N) :
    ∃ c : Tgt m, (∫⁻ w in cube s x₀, ‖φ w - c‖ₑ ^ p) ≤
        ENNReal.ofReal s ^ p * 2 ^ N * ∫⁻ w in cube s x₀, ‖g w‖ₑ ^ p := by
  obtain ⟨c, hc⟩ := eLpNorm_sub_const_cube_le hp hφ hg hweak hs x₀
  refine ⟨c, ?_⟩
  have hp0 : 0 < p := by linarith
  have h := ENNReal.rpow_le_rpow hc hp0.le
  rw [eLpNorm_ofReal_rpow hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eLpNorm_ofReal_rpow hp0, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
  exact h

/-- The constant of the Poincaré–Wirtinger inequality is controlled by the `Lᵖ` norms. -/
theorem enorm_const_le_of_cube {p : ℝ} (hp : 1 ≤ p) {φ : Sp N → Tgt m}
    (hφ : AEStronglyMeasurable φ volume) {s : ℝ} (hs : 0 < s) (x₀ : Sp N) (c : Tgt m)
    {A B : ℝ≥0∞}
    (hA : eLpNorm (fun w => φ w - c) (ENNReal.ofReal p) (volume.restrict (cube s x₀)) ≤ A)
    (hB : eLpNorm φ (ENNReal.ofReal p) (volume.restrict (cube s x₀)) ≤ B) :
    ‖c‖ₑ * (ENNReal.ofReal s ^ N) ^ (1 / p) ≤ A + B := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by simp; linarith
  have hμ : volume.restrict (cube s x₀) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact volume_cube_ne_zero' hs x₀
  have h1 := eLpNorm_const (μ := volume.restrict (cube s x₀)) c hp0 hμ
  rw [Measure.restrict_apply_univ, volume_cube, ENNReal.toReal_ofReal (by linarith)] at h1
  rw [← h1]
  have heq : (fun _ : Sp N => c) = fun w => φ w - (φ w - c) := by funext w; abel
  rw [heq, add_comm]
  refine (eLpNorm_sub_le hφ.restrict (hφ.restrict.sub aestronglyMeasurable_const)
    (by simp; linarith)).trans (add_le_add hB hA)

/-- The (shifted) grid hyperplanes `{x_i ∈ s(ℤ - 1/2)}` form a null set. -/
theorem volume_shifted_grid_null (s : ℝ) :
    volume {x : Sp N | ∃ i, ∃ j : ℤ, x i / s + 1 / 2 = j} = 0 := by
  have : {x : Sp N | ∃ i, ∃ j : ℤ, x i / s + 1 / 2 = j} ⊆
      ⋃ i, ⋃ j : ℤ, {x : Sp N | x i = s * (j - 1 / 2)} := by
    rintro x ⟨i, j, hj⟩
    simp only [mem_iUnion, mem_setOf_eq]
    refine ⟨i, j, ?_⟩
    by_cases hs : s = 0
    · subst hs; simp at hj ⊢
      -- `x i / 0 = 0`, so `1/2 = j` is impossible
      have : (2 : ℝ) * j = 1 := by linarith
      have h2 : (2 * j : ℤ) = 1 := by exact_mod_cast this
      omega
    · rw [← hj]; field_simp; ring
  refine measure_mono_null this (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  rw [volume_pi]
  exact Measure.pi_hyperplane _ i _

/-- Off the shifted grid, every point of `Q_R` lies in a grid cell `gridCell s z` with
`|z_i| ≤ ⌈R/s⌉ + 1`. -/
theorem exists_gridCell_of_mem_cube {s : ℝ} (hs : 0 < s) {R : ℝ} {x : Sp N}
    (hx : x ∈ cube R 0) (hxg : x ∉ {x : Sp N | ∃ i, ∃ j : ℤ, x i / s + 1 / 2 = j}) :
    ∃ z ∈ Finset.Icc (fun _ : Fin N => -(⌈R / s⌉ + 1)) (fun _ => ⌈R / s⌉ + 1),
      x ∈ gridCell s z := by
  refine ⟨fun i => ⌊x i / s + 1 / 2⌋, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    constructor <;> intro i <;> have hxi := hx i (mem_univ i) <;>
      simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] at hxi <;>
      have hR : 0 < R := by linarith [hxi.1, hxi.2]
    · have h1 : (⌊x i / s + 1 / 2⌋ : ℝ) > x i / s + 1 / 2 - 1 := by
        linarith [Int.lt_floor_add_one (x i / s + 1 / 2)]
      have h2 : x i / s > -(R / s) / 2 := by
        have := div_lt_div_of_pos_right hxi.1 hs
        have e : -(R / s) / 2 = -(R / 2) / s := by ring
        linarith
      have h3 : R / s ≤ ⌈R / s⌉ := Int.le_ceil _
      have h4 : 0 < R / s := div_pos hR hs
      have : (-(⌈R / s⌉ + 1) : ℝ) < ⌊x i / s + 1 / 2⌋ := by linarith
      exact_mod_cast this.le
    · have h1 : (⌊x i / s + 1 / 2⌋ : ℝ) ≤ x i / s + 1 / 2 := Int.floor_le _
      have h2 : x i / s < (R / s) / 2 := by
        have := div_lt_div_of_pos_right hxi.2 hs
        have e : (R / s) / 2 = (R / 2) / s := by ring
        linarith
      have h3 : R / s ≤ ⌈R / s⌉ := Int.le_ceil _
      have h4 : 0 < R / s := div_pos hR hs
      have : (⌊x i / s + 1 / 2⌋ : ℝ) < ⌈R / s⌉ + 1 := by linarith
      exact_mod_cast this.le
  · intro i _
    simp only [Pi.smul_apply, zcast, smul_eq_mul, mem_Ioo]
    have hne : (⌊x i / s + 1 / 2⌋ : ℝ) ≠ x i / s + 1 / 2 := fun h =>
      hxg ⟨i, ⌊x i / s + 1 / 2⌋, h.symm⟩
    have h1 : (⌊x i / s + 1 / 2⌋ : ℝ) < x i / s + 1 / 2 := lt_of_le_of_ne (Int.floor_le _) hne
    have h2 : x i / s + 1 / 2 < ⌊x i / s + 1 / 2⌋ + 1 := Int.lt_floor_add_one _
    have e : x i = s * (x i / s) := by field_simp
    have k1 := mul_lt_mul_of_pos_left h1 hs
    have k2 := mul_lt_mul_of_pos_left h2 hs
    simp only [Homogenization.zcast]
    constructor <;> nlinarith

/-- Approximation by piecewise constants on the grid: if every point of `Q_R` off the shifted grid
lies in some cell indexed by `F`, the `Lᵖ` distance of `φ` (vanishing off `Q_R`) to the piecewise
constant function with values `c z` is controlled by the cellwise errors. -/
theorem lintegral_sub_pwconst_le {p : ℝ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) {R : ℝ}
    (F : Finset (Fin N → ℤ))
    (hF : ∀ x ∈ cube R 0, x ∉ {x : Sp N | ∃ i, ∃ j : ℤ, x i / s + 1 / 2 = j} →
      ∃ z ∈ F, x ∈ gridCell s z)
    (φ : Sp N → Tgt m) (hφ0 : ∀ y ∉ cube R 0, φ y = 0) (c : (Fin N → ℤ) → Tgt m) :
    (∫⁻ x, ‖φ x - ∑ z ∈ F, (gridCell s z).indicator (fun _ => c z) x‖ₑ ^ p) ≤
      ∑ z ∈ F, ∫⁻ x in gridCell s z, ‖φ x - c z‖ₑ ^ p := by
  set U := ⋃ z ∈ F, gridCell s z
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion F fun z _ => (isOpen_cube _ _).measurableSet
  have hd : Set.PairwiseDisjoint (F : Set (Fin N → ℤ)) (gridCell s) := fun z _ z' _ h => gridCell_disjoint hs h
  set f := fun x => ‖φ x - ∑ z ∈ F, (gridCell s z).indicator (fun _ => c z) x‖ₑ ^ p
  rw [← lintegral_add_compl f hUm]
  have h0 : ∫⁻ x in Uᶜ, f x = 0 := by
    rw [setLIntegral_congr_fun_ae hUm.compl (g := fun _ => 0), lintegral_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_shifted_grid_null (N := N) s)] with
      x hxG hxU
    have hA : ∑ z ∈ F, (gridCell s z).indicator (fun _ => c z) x = 0 :=
      Finset.sum_eq_zero fun z hz =>
        indicator_of_notMem (fun h => hxU (mem_biUnion (x := z) hz h)) _
    have hφx : φ x = 0 := hφ0 x fun hx => by
      obtain ⟨z, hz, hxz⟩ := hF x hx hxG
      exact hxU (mem_biUnion hz hxz)
    simp only [f, hA, hφx, sub_zero, enorm_zero, ENNReal.zero_rpow_of_pos hp]
  rw [h0, add_zero, lintegral_biUnion_finset hd (fun z _ => (isOpen_cube _ _).measurableSet) f]
  refine Finset.sum_le_sum fun z hz =>
    le_of_eq (setLIntegral_congr_fun (isOpen_cube _ _).measurableSet fun x hx => ?_)
  simp only [f]
  rw [Finset.sum_eq_single z (fun z' _ hne => indicator_of_notMem
      (Set.disjoint_left.1 (gridCell_disjoint hs (Ne.symm hne)) hx) _)
      (fun h => absurd hz h), indicator_of_mem hx]

/-- `Lᵖ` form of the grid approximation estimate. -/
theorem eLpNorm_sub_pwconst_le {p : ℝ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) {R : ℝ}
    (F : Finset (Fin N → ℤ))
    (hF : ∀ x ∈ cube R 0, x ∉ {x : Sp N | ∃ i, ∃ j : ℤ, x i / s + 1 / 2 = j} →
      ∃ z ∈ F, x ∈ gridCell s z)
    (φ : Sp N → Tgt m) (hφ0 : ∀ y ∉ cube R 0, φ y = 0) (g : Sp N → Mat m N)
    (c : (Fin N → ℤ) → Tgt m) (C : ℝ≥0∞)
    (hc : ∀ z ∈ F, eLpNorm (fun w => φ w - c z) (ENNReal.ofReal p)
        (volume.restrict (gridCell s z)) ≤
      C * eLpNorm g (ENNReal.ofReal p) (volume.restrict (gridCell s z))) :
    eLpNorm (fun x => φ x - ∑ z ∈ F, (gridCell s z).indicator (fun _ => c z) x)
      (ENNReal.ofReal p) volume ≤ C * eLpNorm g (ENNReal.ofReal p) volume := by
  rw [← ENNReal.rpow_le_rpow_iff hp, eLpNorm_ofReal_rpow hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_ofReal_rpow hp]
  refine (lintegral_sub_pwconst_le hp hs F hF φ hφ0 c).trans ?_
  have hc' : ∀ z ∈ F, (∫⁻ x in gridCell s z, ‖φ x - c z‖ₑ ^ p) ≤
      C ^ p * ∫⁻ x in gridCell s z, ‖g x‖ₑ ^ p := by
    intro z hz
    have h := ENNReal.rpow_le_rpow (hc z hz) hp.le
    rwa [eLpNorm_ofReal_rpow hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      eLpNorm_ofReal_rpow hp] at h
  refine (Finset.sum_le_sum hc').trans ?_
  rw [← Finset.mul_sum, ← lintegral_biUnion_finset (fun z _ z' _ h => gridCell_disjoint hs h)
    (fun z _ => (isOpen_cube _ _).measurableSet)]
  gcongr
  exact Measure.restrict_le_self

theorem continuous_indicatorConstLp_const {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {t : Set α}
    (ht : MeasurableSet t) (hμt : μ t ≠ ⊤) :
    Continuous fun c : E => indicatorConstLp p ht hμt c := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real t ^ (1 / p.toReal), by positivity⟩)
    fun c c' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub, norm_indicatorConstLp hp0 hp]
  exact le_of_eq (mul_comm _ _)

/-- **Rellich–Kondrachov on a cube.** A sequence bounded in `W^{1,p}_0(Q_R)` has a subsequence
converging in `Lᵖ(ℝᴺ)`. -/
theorem rellich_W1p0 [NeZero N] {p : ℝ} (hp : 1 ≤ p) {R : ℝ}
    (u : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N))
    (hu : ∀ n, u n ∈ W1p0 (ENNReal.ofReal p) (cube R 0)) {M : ℝ}
    (hb1 : ∀ n, eLpNorm (u n).1 (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M)
    (hb2 : ∀ n, eLpNorm (u n).2 (ENNReal.ofReal p) volume ≤ ENNReal.ofReal M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Sp N → Tgt m, MemLp v (ENNReal.ofReal p) volume ∧
      Tendsto (fun n => eLpNorm ((u (φ n)).1 - v) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  set q := ENNReal.ofReal p with hq
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set f : ℕ → Lp (Tgt m) q volume := fun n => (hu n).2.1.toLp _
  set C : ℝ≥0∞ := (2 ^ N : ℝ≥0∞) ^ (1 / p)
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  have key : ∀ ε > 0, ∃ K : Set (Lp (Tgt m) q volume), IsCompact K ∧
      ∀ n, ∃ a ∈ K, dist (f n) a < ε := by
    intro ε hε
    set D := (C * ENNReal.ofReal M).toReal
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    set s := ε / (2 * (D + 1))
    have hs : 0 < s := by positivity
    have hsD : s * D < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    set F := Finset.Icc (fun _ : Fin N => -(⌈R / s⌉ + 1)) (fun _ => ⌈R / s⌉ + 1)
    have hc : ∀ n, ∀ z : Fin N → ℤ, ∃ c : Tgt m,
        eLpNorm (fun w => (u n).1 w - c) q (volume.restrict (gridCell s z)) ≤
          ENNReal.ofReal s * C * eLpNorm (u n).2 q (volume.restrict (gridCell s z)) :=
      fun n z => eLpNorm_sub_const_cube_le hp (hu n).2.1 (hu n).2.2.1 (hu n).2.2.2 hs _
    choose c hc using hc
    set V : ℝ≥0∞ := (ENNReal.ofReal s ^ N) ^ (1 / p)
    have hV0 : V ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hs) _)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
    set B : ℝ≥0∞ := ENNReal.ofReal s * C * ENNReal.ofReal M + ENNReal.ofReal M
    have hBt : B ≠ ⊤ := by
      simp only [B]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)
        ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    set Kc : ℝ := (B / V).toReal
    have hcb : ∀ n z, ‖c n z‖ ≤ Kc := by
      intro n z
      have h := enorm_const_le_of_cube hp (hu n).2.1.1 hs _ (c n z)
        (A := ENNReal.ofReal s * C * ENNReal.ofReal M) (B := ENNReal.ofReal M)
        ((hc n z).trans (by gcongr; exact (eLpNorm_restrict_le _ _ _ _).trans (hb2 n)))
        ((eLpNorm_restrict_le _ _ _ _).trans (hb1 n))
      have h' : ‖c n z‖ₑ ≤ B / V := (ENNReal.le_div_iff_mul_le (Or.inl hV0)
        (Or.inr hBt)).2 h
      have := ENNReal.toReal_mono (ENNReal.div_ne_top hBt hV0) h'
      rwa [toReal_enorm] at this
    have hmeas : ∀ z, MeasurableSet (gridCell s z) := fun z => (isOpen_cube (N := N) _ _).measurableSet
    have hfin : ∀ z, volume (gridCell s z) ≠ ⊤ := fun z => volume_cube_ne_top (N := N) _ _
    let Φ : (F → Tgt m) → Lp (Tgt m) q volume := fun b =>
      ∑ z : F, indicatorConstLp q (hmeas z) (hfin z) (b z)
    have hΦc : Continuous Φ := continuous_finset_sum _ fun z _ =>
      (continuous_indicatorConstLp_const hqt (hmeas z) (hfin z)).comp (continuous_apply z)
    refine ⟨Φ '' closedBall 0 Kc, (isCompact_closedBall 0 Kc).image hΦc, fun n =>
      ⟨Φ (fun z => c n z), mem_image_of_mem _ ?_, ?_⟩⟩
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2 fun z => hcb n z
    · have hcoe : ⇑(Φ (fun z => c n z)) =ᵐ[volume]
          fun x => ∑ z ∈ F, (gridCell s z).indicator (fun _ => c n z) x := by
        have hall : ∀ᵐ x ∂volume, ∀ z : F, indicatorConstLp q (hmeas z) (hfin z) (c n z) x =
            (gridCell s z).indicator (fun _ => c n z) x :=
          ae_all_iff.2 fun z => indicatorConstLp_coeFn
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun z : F => indicatorConstLp q (hmeas z) (hfin z) (c n z)), hall] with x hx hx'
        rw [hx, ← Finset.sum_coe_sort F]
        exact Finset.sum_congr rfl fun z _ => hx' z
      have hed : edist (f n) (Φ (fun z => c n z)) ≤ ENNReal.ofReal s * C * ENNReal.ofReal M := by
        rw [Lp.edist_def, eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hcoe)]
        refine (eLpNorm_sub_pwconst_le hp0 hs F (fun x hx hxg => exists_gridCell_of_mem_cube hs hx hxg)
          (u n).1 (hu n).1 (u n).2 (c n) _ (fun z _ => hc n z)).trans ?_
        gcongr; exact hb2 n
      rw [dist_edist]
      refine lt_of_le_of_lt (ENNReal.toReal_mono (by
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)
          ENNReal.ofReal_ne_top) hed) ?_
      rw [mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]
      exact hsD
  have htb : TotallyBounded (range f) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨K, hK, hKf⟩ := key (ε / 2) (half_pos hε)
    obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨a, haK, ha⟩ := hKf n
    obtain ⟨y, hy, hay⟩ := mem_iUnion₂.1 (hcov haK)
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    rw [mem_ball] at hay ⊢
    linarith [dist_triangle (f n) a y]
  have hcpt : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, hφ, ⇑L, Lp.memLp L, ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 hlim).congr' (Eventually.of_forall fun n => ?_)
  simp only [comp_apply, f]
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub EventuallyEq.rfl)

end StochHomog
