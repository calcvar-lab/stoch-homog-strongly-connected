import StochHomog.RellichDomain
import Homogenization.SobolevCompact

/-!
# The Poincaré–Wirtinger inequality on connected cells

* `eLpNorm_sub_const_cube_le_of_subset`: Poincaré–Wirtinger on a cube `Q ⊆ U` for a function
  with weak gradient on the open set `U` (no margin: inner cubes and Fatou's lemma);
* `rellich_cube`: Rellich–Kondrachov on a cube, without boundary condition;
* `ae_eq_const_of_grad_zero`: a function with zero weak gradient on a connected open set is a.e.
  constant;
* `poincareWirtinger_cell`: the Poincaré–Wirtinger inequality on the connected cells
  `]0,1[ᴺ ∖ cl H` (`PWCell`), by contradiction and compactness.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- Poincaré–Wirtinger on a cube with a margin inside the domain of the weak gradient. -/
theorem eLpNorm_sub_const_cube_le_margin [NeZero N] {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)}
    {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad U φ g) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) {x₀ : Sp N} (hU : ∀ z ∈ cube s x₀, closedBall z δ ⊆ U) :
    ∃ c : Tgt m, eLpNorm (fun w => φ w - c) (ENNReal.ofReal p) (volume.restrict (cube s x₀)) ≤
      ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (cube s x₀)) := by
  set φ' := hφ.1.mk φ
  have hφ'm : Measurable φ' := hφ.1.stronglyMeasurable_mk.measurable
  have hφφ' : φ =ᵐ[volume] φ' := hφ.1.ae_eq_mk
  obtain ⟨c, hc⟩ := exists_center_pw hp hφ'm (hφ.ae_eq hφφ') hg
    (HasWeakGrad.congr_ae_left hweak hφφ') hs hδ (x₀ := x₀) hU 0
  refine ⟨c, ?_⟩
  simp only [ContinuousLinearMap.zero_apply, sub_zero] at hc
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

theorem cube_subset_cube_of_le {s s' : ℝ} (h : s' ≤ s) (x₀ : Sp N) :
    cube s' x₀ ⊆ cube s x₀ := fun z hz i _ => by
  have := hz i (mem_univ i)
  simp only [mem_Ioo] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- **Poincaré–Wirtinger on a cube `Q ⊆ U`** for a function with weak gradient on `U`:
the inequality on the inner cubes `Q_{s - t}` (which have a margin in `U`) passes to the limit
`t → 0` by Fatou's lemma, along a convergent subsequence of the constants. -/
theorem eLpNorm_sub_const_cube_le_of_subset [NeZero N] {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)}
    {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (hφ : MemLp φ (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal p) volume) (hweak : HasWeakGrad U φ g) {s : ℝ} (hs : 0 < s)
    {x₀ : Sp N} (hQ : cube s x₀ ⊆ U) :
    ∃ c : Tgt m, eLpNorm (fun w => φ w - c) (ENNReal.ofReal p) (volume.restrict (cube s x₀)) ≤
      ENNReal.ofReal s * (2 ^ N : ℝ≥0∞) ^ (1 / p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (cube s x₀)) := by
  have hp0 : 0 < p := by linarith
  set q := ENNReal.ofReal p
  set C : ℝ≥0∞ := (2 ^ N : ℝ≥0∞) ^ (1 / p)
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  set Q := cube s x₀
  set A := ENNReal.ofReal s * C * eLpNorm g q (volume.restrict Q)
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)
    (hg.restrict Q).eLpNorm_ne_top
  set t : ℕ → ℝ := fun n => s / (n + 2)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have hts : ∀ n, t n ≤ s / 2 := fun n => by
    simp only [t]; exact div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hst : ∀ n, 0 < s - t n := fun n => by linarith [hts n]
  have hmarg : ∀ n, ∀ z ∈ cube (s - t n) x₀, closedBall z (t n / 4) ⊆ U := by
    intro n z hz w hw
    refine hQ fun i _ => ?_
    have hzi := hz i (mem_univ i)
    have hwi : |w i - z i| ≤ t n / 4 := by
      have := (dist_le_pi_dist w z i).trans (mem_closedBall.1 hw)
      rwa [Real.dist_eq] at this
    rw [abs_le] at hwi
    simp only [mem_Ioo] at hzi ⊢
    constructor <;> linarith [ht0 n, hzi.1, hzi.2, hwi.1, hwi.2]
  have hc : ∀ n, ∃ c : Tgt m, eLpNorm (fun w => φ w - c) q
      (volume.restrict (cube (s - t n) x₀)) ≤ ENNReal.ofReal (s - t n) * C *
        eLpNorm g q (volume.restrict (cube (s - t n) x₀)) := fun n =>
    eLpNorm_sub_const_cube_le_margin hp hφ hg hweak (hst n) (by linarith [ht0 n]) (hmarg n)
  choose c hc using hc
  have hsub : ∀ n, cube (s - t n) x₀ ⊆ Q := fun n =>
    cube_subset_cube_of_le (by linarith [ht0 n]) x₀
  have hA : ∀ n, eLpNorm (fun w => φ w - c n) q (volume.restrict (cube (s - t n) x₀)) ≤ A :=
    fun n => (hc n).trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [ht0 n]))
      le_rfl) (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub n) le_rfl)))
  set B := eLpNorm φ q volume
  have hBt : B ≠ ⊤ := hφ.eLpNorm_ne_top
  set V0 : ℝ≥0∞ := (ENNReal.ofReal (s / 2) ^ N) ^ (1 / p)
  have hV0 : V0 ≠ 0 := (ENNReal.rpow_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by linarith)) _)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
  set K : ℝ := ((A + B) / V0).toReal
  have hcb : ∀ n, c n ∈ closedBall (0 : Tgt m) K := by
    intro n
    rw [mem_closedBall_zero_iff]
    have h := enorm_const_le_of_cube hp hφ.1 (hst n) x₀ (c n) (hA n)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hV : V0 ≤ (ENNReal.ofReal (s - t n) ^ N) ^ (1 / p) := by
      simp only [V0]
      gcongr
      first | linarith [hts n] | exact ENNReal.ofReal_le_ofReal (by linarith [hts n])
    have h' : ‖c n‖ₑ * V0 ≤ A + B := le_trans (mul_le_mul' le_rfl hV) h
    have h'' : ‖c n‖ₑ ≤ (A + B) / V0 :=
      (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inr (ENNReal.add_ne_top.2 ⟨hAt, hBt⟩))).2 h'
    have := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hAt, hBt⟩) hV0) h''
    rwa [toReal_enorm] at this
  obtain ⟨cl, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hcb
  refine ⟨cl, ?_⟩
  rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_ofReal_rpow hp0]
  set F : ℕ → Sp N → ℝ≥0∞ := fun n =>
    (cube (s - t (ψ n)) x₀).indicator (fun w => ‖φ w - c (ψ n)‖ₑ ^ p)
  have htlim : Tendsto (fun n => t (ψ n)) atTop (𝓝 0) := by
    have h1 : Tendsto t atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat s
      have h2 : Tendsto (fun n : ℕ => s / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        this.comp (tendsto_add_atTop_nat 2)
      refine h2.congr fun n => ?_
      simp [t]
    exact h1.comp hψ.tendsto_atTop
  have hpt : ∀ w ∈ Q, ‖φ w - cl‖ₑ ^ p ≤ liminf (fun n => F n w) atTop := by
    intro w hw
    have hη : ‖w - x₀‖ < s / 2 := by
      rw [pi_norm_lt_iff (by linarith)]
      intro i
      have := hw i (mem_univ i)
      simp only [mem_Ioo] at this
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [this.1, this.2]
    have hev : ∀ᶠ n in atTop, w ∈ cube (s - t (ψ n)) x₀ := by
      filter_upwards [(tendsto_order.1 htlim).2 (2 * (s / 2 - ‖w - x₀‖)) (by linarith)]
        with n hn i _
      have := (norm_le_pi_norm (w - x₀) i)
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at this
      simp only [mem_Ioo]
      constructor <;> linarith [this.1, this.2]
    have hconv : Tendsto (fun n => F n w) atTop (𝓝 (‖φ w - cl‖ₑ ^ p)) := by
      have h1 : Tendsto (fun n => ‖φ w - c (ψ n)‖ₑ ^ p) atTop (𝓝 (‖φ w - cl‖ₑ ^ p)) :=
        ((ENNReal.continuous_rpow_const.comp continuous_enorm).tendsto _).comp
          (tendsto_const_nhds.sub hlim)
      refine h1.congr' ?_
      filter_upwards [hev] with n hn
      simp only [F, indicator_of_mem hn]
    exact hconv.liminf_eq.symm.le
  have hF : ∀ n, AEMeasurable (F n) volume := fun n =>
    ((hφ.1.sub aestronglyMeasurable_const).enorm.pow_const p).indicator
      (isOpen_cube _ _).measurableSet
  calc ∫⁻ w in Q, ‖φ w - cl‖ₑ ^ p ≤ ∫⁻ w, liminf (fun n => F n w) atTop := by
        rw [← lintegral_indicator (isOpen_cube _ _).measurableSet]
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ Q
        · rw [indicator_of_mem hw]; exact hpt w hw
        · rw [indicator_of_notMem hw]; exact bot_le
    _ ≤ liminf (fun n => ∫⁻ w, F n w) atTop := lintegral_liminf_le' hF
    _ ≤ A ^ p := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
        simp only [F]
        rw [lintegral_indicator (isOpen_cube _ _).measurableSet, ← eLpNorm_ofReal_rpow hp0]
        exact ENNReal.rpow_le_rpow (hA (ψ n)) hp0.le

/-! ### Rellich–Kondrachov on a cube without boundary condition -/

/-- The cell `cube s (s z + x₀)` of the grid of side `s` centred at `x₀`. -/
def oCell (s : ℝ) (x₀ : Sp N) (z : Fin N → ℤ) : Set (Sp N) := cube s (s • zcast z + x₀)

theorem oCell_disjoint {s : ℝ} (hs : 0 < s) (x₀ : Sp N) {z z' : Fin N → ℤ} (h : z ≠ z') :
    Disjoint (oCell s x₀ z) (oCell s x₀ z') := by
  simp only [oCell, cube_add]
  exact (gridCell_disjoint hs h).preimage _

theorem measurableSet_oCell (s : ℝ) (x₀ : Sp N) (z : Fin N → ℤ) :
    MeasurableSet (oCell s x₀ z) := (isOpen_cube _ _).measurableSet

theorem volume_oCell_ne_top (s : ℝ) (x₀ : Sp N) (z : Fin N → ℤ) :
    volume (oCell s x₀ z) ≠ ⊤ := volume_cube_ne_top _ _

/-- The hyperplanes of the grid centred at `x₀` form a null set. -/
theorem volume_oGrid_null (s : ℝ) (x₀ : Sp N) :
    volume {x : Sp N | ∃ i, ∃ j : ℤ, (x i - x₀ i) / s + 1 / 2 = j} = 0 := by
  have : {x : Sp N | ∃ i, ∃ j : ℤ, (x i - x₀ i) / s + 1 / 2 = j} ⊆
      ⋃ i, ⋃ j : ℤ, {x : Sp N | x i = x₀ i + s * (j - 1 / 2)} := by
    rintro x ⟨i, j, hj⟩
    simp only [mem_iUnion, mem_setOf_eq]
    refine ⟨i, j, ?_⟩
    by_cases hs : s = 0
    · subst hs; simp at hj
      have : (2 : ℝ) * j = 1 := by linarith
      have h2 : (2 * j : ℤ) = 1 := by exact_mod_cast this
      omega
    · rw [← hj]; field_simp; ring
  refine measure_mono_null this (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  rw [volume_pi]
  exact Measure.pi_hyperplane _ i _

/-- The cells indexed by `[-l, l]ᴺ` of the grid of side `R/(2l+1)` tile `cube R x₀`. -/
theorem oCell_subset_cube {R : ℝ} (l : ℕ) (x₀ : Sp N) {z : Fin N → ℤ}
    (hz : z ∈ Finset.Icc (fun _ : Fin N => -(l : ℤ)) (fun _ => (l : ℤ))) :
    oCell (R / (2 * l + 1)) x₀ z ⊆ cube R x₀ := by
  intro y hy i _
  rw [Finset.mem_Icc] at hz
  have h1 : (-(l : ℤ)) ≤ z i := hz.1 i
  have h2 : z i ≤ l := hz.2 i
  have h1' : -(l : ℝ) ≤ z i := by exact_mod_cast h1
  have h2' : (z i : ℝ) ≤ l := by exact_mod_cast h2
  have hyi := hy i (mem_univ i)
  simp only [Pi.add_apply, Pi.smul_apply, zcast, smul_eq_mul, mem_Ioo] at hyi ⊢
  set s := R / (2 * l + 1)
  have hR : R = s * (2 * l + 1) := by simp only [s]; field_simp
  rw [hR]
  constructor <;> nlinarith [hyi.1, hyi.2]

theorem exists_oCell_of_mem_cube {R : ℝ} (l : ℕ) {x₀ x : Sp N} (hx : x ∈ cube R x₀)
    (hxg : x ∉ {x : Sp N | ∃ i, ∃ j : ℤ, (x i - x₀ i) / (R / (2 * l + 1)) + 1 / 2 = j}) :
    ∃ z ∈ Finset.Icc (fun _ : Fin N => -(l : ℤ)) (fun _ => (l : ℤ)),
      x ∈ oCell (R / (2 * l + 1)) x₀ z := by
  set s := R / (2 * l + 1)
  have hl : (0 : ℝ) < 2 * l + 1 := by positivity
  refine ⟨fun i => ⌊(x i - x₀ i) / s + 1 / 2⌋, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    constructor <;> intro i <;> have hxi := hx i (mem_univ i) <;>
      simp only [mem_Ioo] at hxi <;>
      have hR : 0 < R := by linarith [hxi.1, hxi.2]
    all_goals have hs : 0 < s := div_pos hR hl
    all_goals have e : (x i - x₀ i) / s * s = x i - x₀ i := by field_simp
    all_goals have hRs : R = s * (2 * l + 1) := by simp only [s]; field_simp
    · have h1 : (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) > (x i - x₀ i) / s + 1 / 2 - 1 := by
        linarith [Int.lt_floor_add_one ((x i - x₀ i) / s + 1 / 2)]
      have h2 : (x i - x₀ i) / s > -(l : ℝ) - 1 / 2 := by
        by_contra hc; push_neg at hc
        have := mul_le_mul_of_nonneg_right hc hs.le
        rw [e] at this; nlinarith [hxi.1]
      have : (-(l : ℤ) : ℝ) - 1 < ⌊(x i - x₀ i) / s + 1 / 2⌋ := by push_cast; linarith
      have h3 : -(l : ℤ) - 1 < ⌊(x i - x₀ i) / s + 1 / 2⌋ := by exact_mod_cast this
      show -(l : ℤ) ≤ ⌊(x i - x₀ i) / s + 1 / 2⌋
      omega
    · have h1 : (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) ≤ (x i - x₀ i) / s + 1 / 2 := Int.floor_le _
      have h2 : (x i - x₀ i) / s < (l : ℝ) + 1 / 2 := by
        by_contra hc; push_neg at hc
        have := mul_le_mul_of_nonneg_right hc hs.le
        rw [e] at this; nlinarith [hxi.2]
      have : (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) < (l : ℤ) + 1 := by push_cast; linarith
      have h3 : ⌊(x i - x₀ i) / s + 1 / 2⌋ < (l : ℤ) + 1 := by exact_mod_cast this
      show ⌊(x i - x₀ i) / s + 1 / 2⌋ ≤ (l : ℤ)
      omega
  · intro i _
    have hxi := hx i (mem_univ i)
    simp only [mem_Ioo] at hxi
    have hR : 0 < R := by linarith [hxi.1, hxi.2]
    have hs : 0 < s := div_pos hR hl
    simp only [Pi.add_apply, Pi.smul_apply, Homogenization.zcast, smul_eq_mul, mem_Ioo]
    have hne : (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) ≠ (x i - x₀ i) / s + 1 / 2 := fun h =>
      hxg ⟨i, ⌊(x i - x₀ i) / s + 1 / 2⌋, h.symm⟩
    have h1 : (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) < (x i - x₀ i) / s + 1 / 2 :=
      lt_of_le_of_ne (Int.floor_le _) hne
    have h2 : (x i - x₀ i) / s + 1 / 2 < ⌊(x i - x₀ i) / s + 1 / 2⌋ + 1 := Int.lt_floor_add_one _
    have e : x i - x₀ i = s * ((x i - x₀ i) / s) := by field_simp
    have k1 := mul_lt_mul_of_pos_left h1 hs
    have k2 := mul_lt_mul_of_pos_left h2 hs
    show s * (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) + x₀ i - s / 2 < x i ∧
      x i < s * (⌊(x i - x₀ i) / s + 1 / 2⌋ : ℝ) + x₀ i + s / 2
    constructor <;> nlinarith

/-- Grid approximation estimate on the cube `Y = cube R x₀`. -/
theorem lintegral_sub_pwconst_cube_le {p : ℝ} (hp : 0 < p) {s : ℝ} (hs : 0 < s) {Y : Set (Sp N)}
    {x₀ : Sp N} (F : Finset (Fin N → ℤ))
    (hF : ∀ x ∈ Y, x ∉ {x : Sp N | ∃ i, ∃ j : ℤ, (x i - x₀ i) / s + 1 / 2 = j} →
      ∃ z ∈ F, x ∈ oCell s x₀ z)
    (φ : Sp N → Tgt m) (c : (Fin N → ℤ) → Tgt m) :
    (∫⁻ x in Y, ‖φ x - ∑ z ∈ F, (oCell s x₀ z).indicator (fun _ => c z) x‖ₑ ^ p) ≤
      ∑ z ∈ F, ∫⁻ x in oCell s x₀ z, ‖φ x - c z‖ₑ ^ p := by
  set G := {x : Sp N | ∃ i, ∃ j : ℤ, (x i - x₀ i) / s + 1 / 2 = j}
  set U := ⋃ z ∈ F, oCell s x₀ z
  have hd : Set.PairwiseDisjoint (F : Set (Fin N → ℤ)) (oCell s x₀) :=
    fun z _ z' _ h => oCell_disjoint hs x₀ h
  set f := fun x => ‖φ x - ∑ z ∈ F, (oCell s x₀ z).indicator (fun _ => c z) x‖ₑ ^ p
  have hYU : Y ⊆ U ∪ G := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact Or.inr hxG
    · obtain ⟨z, hz, hxz⟩ := hF x hx hxG
      exact Or.inl (mem_biUnion hz hxz)
  calc ∫⁻ x in Y, f x ≤ ∫⁻ x in U ∪ G, f x := lintegral_mono_set hYU
    _ ≤ (∫⁻ x in U, f x) + ∫⁻ x in G, f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in U, f x := by
        rw [setLIntegral_measure_zero _ _ (volume_oGrid_null s x₀), add_zero]
    _ = ∑ z ∈ F, ∫⁻ x in oCell s x₀ z, f x :=
        lintegral_biUnion_finset hd (fun z _ => measurableSet_oCell _ _ _) f
    _ = ∑ z ∈ F, ∫⁻ x in oCell s x₀ z, ‖φ x - c z‖ₑ ^ p := by
        refine Finset.sum_congr rfl fun z hz =>
          setLIntegral_congr_fun (measurableSet_oCell _ _ _) fun x hx => ?_
        simp only [f]
        rw [Finset.sum_eq_single z (fun z' _ hne => indicator_of_notMem
            (Set.disjoint_left.1 (oCell_disjoint hs x₀ (Ne.symm hne)) hx) _)
            (fun h => absurd hz h), indicator_of_mem hx]

/-- **Rellich–Kondrachov on a cube** (no boundary condition): if `φₙ` has weak gradient `gₙ` on
`Y = cube R x₀` and `(φₙ, gₙ)` is bounded in `Lᵖ(Y)`, a subsequence of `φₙ` converges in `Lᵖ(Y)`.
The cells of the grid of side `R/(2l+1)` tile `Y`, and Poincaré–Wirtinger holds on each cell
(`eLpNorm_sub_const_cube_le_of_subset`). -/
theorem rellich_cube [NeZero N] {p : ℝ} (hp : 1 ≤ p) {R : ℝ} {x₀ : Sp N}
    (φ : ℕ → Sp N → Tgt m) (g : ℕ → Sp N → Mat m N)
    (hφ : ∀ n, MemLp (φ n) (ENNReal.ofReal p) volume)
    (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) volume)
    (hw : ∀ n, HasWeakGrad (cube R x₀) (φ n) (g n)) {M : ℝ}
    (hb1 : ∀ n, eLpNorm (φ n) (ENNReal.ofReal p) (volume.restrict (cube R x₀)) ≤ ENNReal.ofReal M)
    (hb2 : ∀ n, eLpNorm (g n) (ENNReal.ofReal p) (volume.restrict (cube R x₀)) ≤ ENNReal.ofReal M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : Sp N → Tgt m,
      MemLp v (ENNReal.ofReal p) (volume.restrict (cube R x₀)) ∧
      Tendsto (fun n => eLpNorm (φ (ψ n) - v) (ENNReal.ofReal p) (volume.restrict (cube R x₀)))
        atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  set q := ENNReal.ofReal p with hq
  set Y := cube R x₀
  set μ := volume.restrict Y
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set f : ℕ → Lp (Tgt m) q μ := fun n => ((hφ n).restrict Y).toLp _
  set C : ℝ≥0∞ := (2 ^ N : ℝ≥0∞) ^ (1 / p)
  have hCt : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  have key : ∀ ε > 0, ∃ K : Set (Lp (Tgt m) q μ), IsCompact K ∧
      ∀ n, ∃ a ∈ K, dist (f n) a < ε := by
    intro ε hε
    set D := (C * ENNReal.ofReal M).toReal
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    -- choose `l` with `R/(2l+1) * D < ε`
    obtain ⟨l, hl⟩ := exists_nat_gt (|R| * (D + 1) / ε)
    set s := R / (2 * l + 1)
    have hl1 : (0 : ℝ) < 2 * l + 1 := by positivity
    by_cases hR : R ≤ 0
    · -- empty cube: everything vanishes
      refine ⟨{0}, isCompact_singleton, fun n => ⟨0, rfl, ?_⟩⟩
      have hY : Y = ∅ := cube_eq_empty_of_nonpos hR x₀
      have hμ : μ = 0 := by simp [μ, hY]
      have hμu : μ univ = 0 := by rw [hμ]; rfl
      have h0 : f n = 0 := Lp.eq_zero_iff_ae_eq_zero.2
        (ae_iff.2 (measure_mono_null (subset_univ _) hμu))
      rw [h0, dist_self]; exact hε
    push_neg at hR
    have hs : 0 < s := div_pos hR hl1
    have hsD : s * D < ε := by
      have h1 : R * (D + 1) / ε < l := by rwa [abs_of_pos hR] at hl
      rw [div_lt_iff₀ hε] at h1
      have h2 : s * (2 * l + 1) = R := by simp only [s]; field_simp
      nlinarith
    set F := Finset.Icc (fun _ : Fin N => -(l : ℤ)) (fun _ => (l : ℤ))
    have hFY : ∀ z ∈ F, oCell s x₀ z ⊆ Y := fun z hz => oCell_subset_cube l x₀ hz
    have hc : ∀ n, ∀ z : Fin N → ℤ, ∃ c : Tgt m, z ∈ F →
        eLpNorm (fun w => φ n w - c) q (volume.restrict (oCell s x₀ z)) ≤
          ENNReal.ofReal s * C * eLpNorm (g n) q (volume.restrict (oCell s x₀ z)) := by
      intro n z
      by_cases hz : z ∈ F
      · obtain ⟨c, hc⟩ := eLpNorm_sub_const_cube_le_of_subset hp (hφ n) (hg n) (hw n) hs
          (hFY z hz)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose c hc using hc
    set V : ℝ≥0∞ := (ENNReal.ofReal s ^ N) ^ (1 / p)
    have hV0 : V ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hs) _)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
    set B : ℝ≥0∞ := ENNReal.ofReal s * C * ENNReal.ofReal M + ENNReal.ofReal M
    have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hCt) ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    set Kc : ℝ := (B / V).toReal
    have hcb : ∀ n, ∀ z ∈ F, ‖c n z‖ ≤ Kc := by
      intro n z hz
      have hres : volume.restrict (oCell s x₀ z) ≤ μ := Measure.restrict_mono (hFY z hz) le_rfl
      have h := enorm_const_le_of_cube hp (hφ n).1 hs _ (c n z)
        (A := ENNReal.ofReal s * C * ENNReal.ofReal M) (B := ENNReal.ofReal M)
        ((hc n z hz).trans (mul_le_mul' le_rfl ((eLpNorm_mono_measure _ hres).trans (hb2 n))))
        ((eLpNorm_mono_measure _ hres).trans (hb1 n))
      have h' : ‖c n z‖ₑ ≤ B / V := (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inr hBt)).2 h
      have := ENNReal.toReal_mono (ENNReal.div_ne_top hBt hV0) h'
      rwa [toReal_enorm] at this
    have hmeas : ∀ z, MeasurableSet (oCell s x₀ z) := measurableSet_oCell s x₀
    have hfin : ∀ z, μ (oCell s x₀ z) ≠ ⊤ := fun z =>
      ((Measure.restrict_apply_le _ _).trans_lt (volume_oCell_ne_top s x₀ z).lt_top).ne
    let Φ : (F → Tgt m) → Lp (Tgt m) q μ := fun b =>
      ∑ z : F, indicatorConstLp q (hmeas z) (hfin z) (b z)
    have hΦc : Continuous Φ := continuous_finset_sum _ fun z _ =>
      (continuous_indicatorConstLp_const hqt (hmeas z) (hfin z)).comp (continuous_apply z)
    refine ⟨Φ '' closedBall 0 Kc, (isCompact_closedBall 0 Kc).image hΦc, fun n =>
      ⟨Φ (fun z => c n z), mem_image_of_mem _ ?_, ?_⟩⟩
    · rw [mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2 fun z => hcb n z z.2
    · have hcoe : ⇑(Φ (fun z => c n z)) =ᵐ[μ]
          fun x => ∑ z ∈ F, (oCell s x₀ z).indicator (fun _ => c n z) x := by
        have hall : ∀ᵐ x ∂μ, ∀ z : F, indicatorConstLp q (hmeas z) (hfin z) (c n z) x =
            (oCell s x₀ z).indicator (fun _ => c n z) x :=
          ae_all_iff.2 fun z => indicatorConstLp_coeFn
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun z : F => indicatorConstLp q (hmeas z) (hfin z) (c n z)), hall] with x hx hx'
        rw [hx, ← Finset.sum_coe_sort F]
        exact Finset.sum_congr rfl fun z _ => hx' z
      have hed : edist (f n) (Φ (fun z => c n z)) ≤
          ENNReal.ofReal s * C * ENNReal.ofReal M := by
        rw [Lp.edist_def, eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub hcoe)]
        rw [← ENNReal.rpow_le_rpow_iff hp0]
        change eLpNorm (fun x => φ n x - ∑ z ∈ F, (oCell s x₀ z).indicator
          (fun _ => c n z) x) q μ ^ p ≤ _
        rw [eLpNorm_ofReal_rpow hp0]
        refine (lintegral_sub_pwconst_cube_le hp0 hs F
          (fun x hx hxg => exists_oCell_of_mem_cube l hx hxg) (φ n) (c n)).trans ?_
        have hc' : ∀ z ∈ F, (∫⁻ x in oCell s x₀ z, ‖φ n x - c n z‖ₑ ^ p) ≤
            (ENNReal.ofReal s * C) ^ p * ∫⁻ x in oCell s x₀ z, ‖g n x‖ₑ ^ p := by
          intro z hz
          have h := ENNReal.rpow_le_rpow (hc n z hz) hp0.le
          rwa [eLpNorm_ofReal_rpow hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            eLpNorm_ofReal_rpow hp0] at h
        refine (Finset.sum_le_sum hc').trans ?_
        rw [← Finset.mul_sum, ← lintegral_biUnion_finset
          (fun z _ z' _ h => oCell_disjoint hs x₀ h) (fun z _ => hmeas z),
          show (ENNReal.ofReal s * C * ENNReal.ofReal M) ^ p =
            (ENNReal.ofReal s * C) ^ p * ENNReal.ofReal M ^ p from
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        gcongr
        calc (∫⁻ x in ⋃ z ∈ F, oCell s x₀ z, ‖g n x‖ₑ ^ p) ≤ ∫⁻ x in Y, ‖g n x‖ₑ ^ p :=
              lintegral_mono_set (iUnion₂_subset hFY)
          _ = eLpNorm (g n) q μ ^ p := (eLpNorm_ofReal_rpow hp0 _).symm
          _ ≤ ENNReal.ofReal M ^ p := ENNReal.rpow_le_rpow (hb2 n) hp0.le
      rw [dist_edist]
      refine lt_of_le_of_lt (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top hCt) ENNReal.ofReal_ne_top) hed) ?_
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
  obtain ⟨L, -, ψ, hψ, hlim⟩ := hcpt.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨ψ, hψ, ⇑L, Lp.memLp L, ?_⟩
  refine (tendsto_iff_edist_tendsto_0.1 hlim).congr' (Eventually.of_forall fun n => ?_)
  simp only [comp_apply, f]
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae ((MemLp.coeFn_toLp _).sub EventuallyEq.rfl)

/-! ### Functions with zero weak gradient -/

theorem cube_subset_ball (r : ℝ) (x : Sp N) (hr : 0 < r) : cube r x ⊆ ball x r := by
  intro y hy
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  have := hy i (mem_univ i)
  simp only [mem_Ioo] at this
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [this.1, this.2]

theorem exists_cube_subset_of_isOpen {O : Set (Sp N)} (hOo : IsOpen O) {x : Sp N} (hx : x ∈ O) :
    ∃ r > 0, cube r x ⊆ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo x hx
  exact ⟨ε, hε, (cube_subset_ball ε x hε).trans hεO⟩

theorem mem_cube_self {r : ℝ} (hr : 0 < r) (x : Sp N) : x ∈ cube r x := fun i _ => by
  simp only [mem_Ioo]; constructor <;> linarith

/-- A function with zero weak gradient on a cube `Q ⊆ U` is a.e. constant on `Q`. -/
theorem ae_eq_const_cube_of_grad_zero [NeZero N] {p : ℝ} (hp : 1 ≤ p) {U : Set (Sp N)}
    {φ : Sp N → Tgt m} (hφ : MemLp φ (ENNReal.ofReal p) volume) (hweak : HasWeakGrad U φ 0)
    {r : ℝ} (hr : 0 < r) {x : Sp N} (hQ : cube r x ⊆ U) :
    ∃ c : Tgt m, ∀ᵐ y ∂volume.restrict (cube r x), φ y = c := by
  obtain ⟨c, hc⟩ := eLpNorm_sub_const_cube_le_of_subset hp hφ (MemLp.zero (ε := Mat m N))
    hweak hr hQ
  rw [eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff
    (f := fun w => φ w - c) ((hφ.1.sub aestronglyMeasurable_const).restrict)
    (by simp; linarith)] at hc
  exact ⟨c, hc.mono fun y hy => sub_eq_zero.1 hy⟩

/-- **A function with zero weak gradient on a connected open set is a.e. constant.** -/
theorem ae_eq_const_of_grad_zero [NeZero N] {p : ℝ} (hp : 1 ≤ p) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOc : IsPreconnected O) {φ : Sp N → Tgt m}
    (hφ : MemLp φ (ENNReal.ofReal p) volume) (hweak : HasWeakGrad O φ 0) :
    ∃ c : Tgt m, ∀ᵐ x ∂volume.restrict O, φ x = c := by
  rcases O.eq_empty_or_nonempty with hO | ⟨x₁, hx₁⟩
  · exact ⟨0, by simp [hO]⟩
  have hloc : ∀ x ∈ O, ∃ r > 0, cube r x ⊆ O ∧ ∃ c : Tgt m,
      ∀ᵐ y ∂volume.restrict (cube r x), φ y = c := fun x hx => by
    obtain ⟨r, hr, hrO⟩ := exists_cube_subset_of_isOpen hOo hx
    exact ⟨r, hr, hrO, ae_eq_const_cube_of_grad_zero hp hφ hweak hr hrO⟩
  obtain ⟨r₁, hr₁, hr₁O, c₀, hc₀⟩ := hloc x₁ hx₁
  set P : Tgt m → Set (Sp N) := fun c =>
    {x | ∃ r > 0, cube r x ⊆ O ∧ ∀ᵐ y ∂volume.restrict (cube r x), φ y = c}
  -- the sets `P c` are open
  have hPo : ∀ c, IsOpen (P c) := by
    intro c
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, hrO, hrc⟩
    refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
    have hyQ : y ∈ cube r x := by
      intro i _
      have := (dist_le_pi_dist y x i).trans_lt (mem_ball.1 hy)
      rw [Real.dist_eq, abs_lt] at this
      simp only [mem_Ioo]
      constructor <;> linarith [this.1, this.2]
    obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 (isOpen_cube r x) y hyQ
    have hsub : cube ε y ⊆ cube r x := (cube_subset_ball ε y hε).trans hεQ
    exact ⟨ε, hε, hsub.trans hrO, ae_restrict_of_ae_restrict_of_subset hsub hrc⟩
  -- two constants on overlapping cubes coincide
  have hunique : ∀ x c c', x ∈ P c → x ∈ P c' → c = c' := by
    rintro x c c' ⟨r, hr, -, hc⟩ ⟨r', hr', -, hc'⟩
    set ρ := min r r'
    have hρ : 0 < ρ := lt_min hr hr'
    have h1 : cube ρ x ⊆ cube r x := cube_subset_cube_of_le (min_le_left _ _) x
    have h2 : cube ρ x ⊆ cube r' x := cube_subset_cube_of_le (min_le_right _ _) x
    haveI : (ae (volume.restrict (cube ρ x))).NeBot :=
      ae_restrict_neBot.2 (volume_cube_ne_zero' hρ x)
    obtain ⟨y, hy, hy'⟩ := ((ae_restrict_of_ae_restrict_of_subset h1 hc).and
      (ae_restrict_of_ae_restrict_of_subset h2 hc')).exists
    rw [← hy, hy']
  set u := P c₀
  set v := ⋃ c ∈ ({c₀}ᶜ : Set (Tgt m)), P c
  have hcov : O ⊆ u ∪ v := by
    intro x hx
    obtain ⟨r, hr, hrO, c, hc⟩ := hloc x hx
    by_cases hcc : c = c₀
    · subst hcc; exact Or.inl ⟨r, hr, hrO, hc⟩
    · exact Or.inr (mem_biUnion (x := c) hcc ⟨r, hr, hrO, hc⟩)
  have hOu : O ⊆ u := by
    by_contra hne
    obtain ⟨x, hxO, hxu⟩ := not_subset.1 hne
    have hxv : x ∈ v := (hcov hxO).resolve_left hxu
    obtain ⟨y, hyO, hyu, hyv⟩ := hOc u v (hPo c₀) (isOpen_biUnion fun c _ => hPo c) hcov
      ⟨x₁, hx₁, ⟨r₁, hr₁, hr₁O, hc₀⟩⟩ ⟨x, hxO, hxv⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hyv
    exact hc (hunique y c c₀ hyc hyu)
  refine ⟨c₀, ?_⟩
  set S := {x | x ∈ O ∧ φ x ≠ c₀}
  have hS : volume S = 0 := by
    refine measure_null_of_locally_null S fun x hx => ?_
    obtain ⟨r, hr, -, hrc⟩ := hOu hx.1
    refine ⟨S ∩ cube r x, inter_mem_nhdsWithin S ((isOpen_cube r x).mem_nhds (mem_cube_self hr x)),
      ?_⟩
    rw [ae_restrict_iff' (isOpen_cube r x).measurableSet, ae_iff] at hrc
    refine measure_mono_null (fun y hy => ?_) hrc
    simp only [mem_setOf_eq, _root_.not_imp]
    exact ⟨hy.2, hy.1.2⟩
  rw [ae_restrict_iff' hOo.measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) hS
  simp only [mem_setOf_eq, _root_.not_imp] at hy
  exact ⟨hy.1, hy.2⟩

/-- **The weak gradient vanishes in the limit**: if `Wₙ → V` in `Lᵖ` and the weak gradients
`Gₙ` of `Wₙ` on `O` tend to `0` in `Lᵖ`, then `V` has weak gradient `0` on `O`. -/
theorem hasWeakGrad_zero_of_tendsto {p : ℝ} (hp : 1 ≤ p) {O : Set (Sp N)}
    (W : ℕ → Sp N → Tgt m) (G : ℕ → Sp N → Mat m N)
    (hW : ∀ n, MemLp (W n) (ENNReal.ofReal p) volume)
    (hG : ∀ n, MemLp (G n) (ENNReal.ofReal p) volume) (hwk : ∀ n, HasWeakGrad O (W n) (G n))
    {V : Sp N → Tgt m} (hV : MemLp V (ENNReal.ofReal p) volume)
    (hconv : Tendsto (fun n => eLpNorm (W n - V) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hG0 : Tendsto (fun n => eLpNorm (G n) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    HasWeakGrad O V 0 := by
  intro ψ hψ hcs hsub v
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Sp N)
  have hc1 : Continuous fun y => fderiv ℝ ψ y v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : ∀ y, fderiv ℝ ψ y v ≠ 0 → y ∈ closedBall (0 : Sp N) R := fun y hy => by
    by_contra h
    exact hy (by rw [fderiv_eq_zero_of_notMem_tsupport (fun h' => h (hR h'))]; rfl)
  have hs2 : ∀ y, ψ y ≠ 0 → y ∈ closedBall (0 : Sp N) R := fun y hy =>
    hR (subset_tsupport _ hy)
  have h1 := tendsto_integral_smul_of_eLpNorm hp hc1 hs1 hW hV hconv
  set Gv : ℕ → Sp N → Tgt m := fun n y => G n y v
  have hGv : ∀ n, MemLp (Gv n) (ENNReal.ofReal p) volume := fun n =>
    (ContinuousLinearMap.apply ℝ (Tgt m) v).comp_memLp' (hG n)
  have hGv0 : Tendsto (fun n => eLpNorm (Gv n - 0) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (Gv n - 0) (ENNReal.ofReal p) volume ≤
        ‖v‖₊ * eLpNorm (G n) (ENNReal.ofReal p) volume := fun n => by
      have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (f := Gv n - 0)
        (g := G n) (c := ‖v‖₊) (Eventually.of_forall fun y => by
          simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Gv, coe_nnnorm]
          rw [mul_comm]; exact (G n y).le_opNorm v) (ENNReal.ofReal p)
      rwa [ENNReal.smul_def, smul_eq_mul] at this
    have hlim : Tendsto (fun n => (‖v‖₊ : ℝ≥0∞) * eLpNorm (G n) (ENNReal.ofReal p) volume) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hG0 (Or.inr ENNReal.coe_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hle
  have h2 := tendsto_integral_smul_of_eLpNorm hp hψ.continuous hs2 hGv (MemLp.zero) hGv0
  simp only [Pi.zero_apply, smul_zero, integral_zero] at h2
  have h3 : Tendsto (fun n => ∫ y, fderiv ℝ ψ y v • W n y) atTop (𝓝 (-0)) := by
    refine (h2.neg).congr fun n => ?_
    rw [hwk n ψ hψ hcs hsub v]
  rw [tendsto_nhds_unique h1 h3]
  simp only [neg_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply, smul_zero, integral_zero]

theorem meanOn_neg (S : Set (Sp N)) (u : Sp N → Tgt m) : meanOn S (-u) = -meanOn S u := by
  funext j
  simp only [meanOn, Pi.neg_apply, integral_neg, mul_neg]

theorem meanOn_smul (S : Set (Sp N)) (t : ℝ) (u : Sp N → Tgt m) :
    meanOn S (t • u) = t • meanOn S u := by
  funext j
  simp only [meanOn, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **Poincaré–Wirtinger from compactness.** On a bounded connected open set `O` on which bounded
sequences of `W^{1,p}(O)` have subsequences converging in `Lᵖ(O)`, the Poincaré–Wirtinger
inequality holds. By contradiction: normalized functions `wₖ` with mean `0`, `‖wₖ‖_p = 1` and
`‖∇wₖ‖_p → 0`; a subsequence converges in `Lᵖ(O)`, the limit has zero weak gradient, hence is
a.e. constant on `O` (`ae_eq_const_of_grad_zero`), and the constant is the limit of the means,
i.e. `0`. -/
theorem exists_poincareWirtinger_of_compact [NeZero N] {r : ℝ} (hr1 : 1 ≤ r) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (hconn : IsConnected O)
    (hRel : ∀ u : ℕ → W1p N m (ENNReal.ofReal r) O,
      (∀ n, eLpNorm (u n).toFun (ENNReal.ofReal r) (volume.restrict O) ≤ 1 ∧
        eLpNorm (u n).grad (ENNReal.ofReal r) (volume.restrict O) ≤ 1) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ V : Sp N → Tgt m,
        MemLp V (ENNReal.ofReal r) (volume.restrict O) ∧
        Tendsto (fun n => eLpNorm ((u (ψ n)).toFun - V) (ENNReal.ofReal r) (volume.restrict O))
          atTop (𝓝 0)) :
    ∃ C₁ : ℝ≥0, CitedPoincareWirtinger (m := m) (ENNReal.ofReal r) O C₁ := by
  haveI : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using hr1⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := Fact.out
  have hr0 : 0 < r := by linarith
  set q := ENNReal.ofReal r
  have hOm := hOo.measurableSet
  have hO0 : volume O ≠ 0 := hOo.measure_ne_zero volume hconn.nonempty
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hOt.lt_top⟩
  by_contra hcon
  push_neg at hcon
  have hbad : ∀ k : ℕ, ∃ v : W1p N m q O, ((k + 1 : ℕ) : ℝ≥0∞) *
      eLpNorm v.grad q (volume.restrict O) <
        eLpNorm (v.toFun - fun _ => meanOn O v.toFun) q (volume.restrict O) := by
    intro k
    have h := hcon ((k + 1 : ℕ) : ℝ≥0)
    simp only [CitedPoincareWirtinger, not_forall, not_le] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, by simpa using hv⟩
  choose v hv using hbad
  set a : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm ((v k).toFun - fun _ => meanOn O (v k).toFun) q (volume.restrict O)
  have ha0 : ∀ k, a k ≠ 0 := fun k => (lt_of_le_of_lt bot_le (hv k)).ne'
  have hat : ∀ k, a k ≠ ⊤ := fun k => ((v k).memLp.sub (memLp_const _)).eLpNorm_ne_top
  set w : ℕ → W1p N m q O := fun k =>
    W1p.smul (W1p.addConst hOo hOb (v k) (-meanOn O (v k).toFun)) (a k).toReal⁻¹
  have hwf : ∀ k, (w k).toFun =
      (a k).toReal⁻¹ • ((v k).toFun - fun _ => meanOn O (v k).toFun) := fun k => by
    show (a k).toReal⁻¹ • ((v k).toFun + fun _ => -meanOn O (v k).toFun) = _
    congr 1
  have hwgd : ∀ k, (w k).grad = (a k).toReal⁻¹ • (v k).grad := fun k => by
    show (a k).toReal⁻¹ • (W1p.addConst hOo hOb (v k) _).grad = _
    rw [W1p.addConst_grad]
  have hinv : ∀ k, ‖(a k).toReal⁻¹‖ₑ = (a k)⁻¹ := fun k => by
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos (ha0 k) (hat k)), ENNReal.ofReal_toReal (hat k)]
  have hwn : ∀ k, eLpNorm (w k).toFun q (volume.restrict O) = 1 := fun k => by
    rw [hwf, eLpNorm_const_smul, hinv]
    exact ENNReal.inv_mul_cancel (ha0 k) (hat k)
  have hwg : ∀ k, eLpNorm (w k).grad q (volume.restrict O) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have hsm : eLpNorm (w k).grad q (volume.restrict O) ≤
        (a k)⁻¹ * eLpNorm (v k).grad q (volume.restrict O) := by
      have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume.restrict O)
        (f := (w k).grad) (g := (v k).grad) (c := ‖(a k).toReal⁻¹‖₊)
        (Eventually.of_forall fun y => by simp only [hwgd, Pi.smul_apply]; exact (nnnorm_smul _ _).le) q
      rwa [ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm, hinv] at this
    refine hsm.trans ?_
    rw [ENNReal.le_inv_iff_mul_le]
    calc (a k)⁻¹ * eLpNorm (v k).grad q (volume.restrict O) * ((k + 1 : ℕ) : ℝ≥0∞) =
          (a k)⁻¹ * (((k + 1 : ℕ) : ℝ≥0∞) * eLpNorm (v k).grad q (volume.restrict O)) := by ring
      _ ≤ (a k)⁻¹ * a k := by gcongr; exact (hv k).le
      _ = 1 := ENNReal.inv_mul_cancel (ha0 k) (hat k)
  have hwg1 : ∀ k, eLpNorm (w k).grad q (volume.restrict O) ≤ 1 := fun k =>
    (hwg k).trans (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos k))
  have hwm : ∀ k, meanOn O (w k).toFun = 0 := fun k => by
    rw [hwf, meanOn_smul]
    have h := meanOn_add_const hO0 hOt ((v k).memLp.integrable hp1) (-meanOn O (v k).toFun)
    rw [show ((v k).toFun - fun _ => meanOn O (v k).toFun) =
      ((v k).toFun + fun _ => -meanOn O (v k).toFun) by funext y; simp [sub_eq_add_neg], h,
      add_neg_cancel, smul_zero]
  obtain ⟨ψ, hψ, V, hVO, hconvO⟩ := hRel w fun k => ⟨(hwn k).le, hwg1 k⟩
  -- the limit has zero weak gradient on the cell
  have hV0 : HasWeakGrad O (O.indicator V) 0 := by
    refine hasWeakGrad_zero_of_tendsto hr1 (fun n => O.indicator (w (ψ n)).toFun)
      (fun n => O.indicator (w (ψ n)).grad)
      (fun n => (memLp_indicator_iff_restrict hOm).2 (w (ψ n)).memLp)
      (fun n => (memLp_indicator_iff_restrict (ε := Mat m N) hOm).2 (w (ψ n)).memLp_grad)
      (fun n => HasWeakGrad.congr_ae_on hOm (w (ψ n)).weak (indicator_ae_eq_restrict hOm).symm
        (indicator_ae_eq_restrict hOm).symm)
      ((memLp_indicator_iff_restrict hOm).2 hVO) ?_ ?_
    · refine hconvO.congr fun n => ?_
      rw [← Set.indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hOm]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).comp
          hψ.tendsto_atTop) (fun _ => bot_le) fun n => ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (ε := Mat m N) hOm]
      refine (hwg (ψ n)).trans ?_
      simp only [comp_apply]
      gcongr
  obtain ⟨c, hc⟩ := ae_eq_const_of_grad_zero hr1 hOo hconn.isPreconnected
    ((memLp_indicator_iff_restrict hOm).2 hVO) hV0
  have hVc : V =ᵐ[volume.restrict O] fun _ => c := by
    filter_upwards [hc, ae_restrict_mem hOm] with y hy hyO
    rwa [indicator_of_mem hyO] at hy
  -- the constant is `0`
  have hkey : ∀ n, ‖c‖ₑ * volume O ^ (1 / q.toReal) ≤
      eLpNorm ((w (ψ n)).toFun - V) q (volume.restrict O) := by
    intro n
    have hm : meanOn O (-(w (ψ n)).toFun + fun _ => c) = c := by
      rw [meanOn_add_const hO0 hOt ((w (ψ n)).memLp.integrable hp1).neg, meanOn_neg, hwm,
        neg_zero, zero_add]
    have h := enorm_meanOn_mul_le hp1 ENNReal.ofReal_ne_top hO0 hOt
      (show AEStronglyMeasurable (-(w (ψ n)).toFun + fun _ => c) (volume.restrict O) from
        (w (ψ n)).memLp.1.neg.add aestronglyMeasurable_const)
    rw [hm] at h
    refine h.trans (le_of_eq ?_)
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hVc] with y hy
    simp [hy]; abel
  have hc0 : ‖c‖ₑ * volume O ^ (1 / q.toReal) = 0 :=
    le_antisymm (ge_of_tendsto' hconvO hkey) bot_le
  have hvol : volume O ^ (1 / q.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hO0) hOt).ne'
  have hc0' : c = 0 := by
    rcases mul_eq_zero.1 hc0 with h | h
    · exact enorm_eq_zero.1 h
    · exact absurd h hvol
  -- contradiction with `‖wₖ‖_p = 1`
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 0) := by
    refine hconvO.congr fun n => ?_
    rw [← hwn (ψ n)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hVc] with y hy
    simp [hy, hc0']
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hone)

/-- **The Poincaré–Wirtinger inequality on the connected cells** `]0,1[ᴺ ∖ cl H` (`PWCell`),
for `1 ≤ p < ∞`: compactness by extension to the cube (`exists_extension_full`) and Rellich on the
cube (`rellich_cube`). -/
theorem poincareWirtinger_cell [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    PWCell N m p := by
  intro H hHo hHY hLip hdisj hconn
  obtain ⟨r, hr1, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ p = ENNReal.ofReal r :=
    ⟨p.toReal, by
      have h : (1 : ℝ≥0∞) ≤ p := Fact.out
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp h, (ENNReal.ofReal_toReal hp).symm⟩
  set q := ENNReal.ofReal r
  set Y : Set (Sp N) := cubeK 1
  set O := Y \ closure H
  have hYo : IsOpen Y := isOpen_cube _ _
  have hYm : MeasurableSet Y := hYo.measurableSet
  have hOo : IsOpen O := hYo.sdiff isClosed_closure
  have hOb : Bornology.IsBounded O := (isBounded_cube _ _).subset diff_subset
  have hOm := hOo.measurableSet
  have hOY : O ⊆ Y := diff_subset
  refine exists_poincareWirtinger_of_compact hr1 hOo hOb hconn fun w hwb => ?_
  obtain ⟨C, hC, hE⟩ := exists_extension_full (m := m) (p := q) ENNReal.ofReal_ne_top hHo hHY hLip
    hdisj
  choose E hEae hEn hEg using fun k => hE (w k)
  set M : ℝ := (C * 2).toReal
  have hM : C * 2 ≠ ⊤ := ENNReal.mul_ne_top hC (by simp)
  have hb1 : ∀ k, eLpNorm (Y.indicator (E k).toFun) q (volume.restrict Y) ≤ ENNReal.ofReal M :=
    fun k => by
      rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hYm), ENNReal.ofReal_toReal hM]
      refine (hEn k).trans ?_
      calc C * eLpNorm (w k).toFun q (volume.restrict O) ≤ C * 1 := by gcongr; exact (hwb k).1
        _ ≤ C * 2 := by gcongr; norm_num
  have hb2 : ∀ k, eLpNorm (Y.indicator (E k).grad) q (volume.restrict Y) ≤ ENNReal.ofReal M :=
    fun k => by
      rw [eLpNorm_congr_ae (indicator_ae_eq_restrict hYm), ENNReal.ofReal_toReal hM]
      refine (hEg k).trans ?_
      calc C * (eLpNorm (w k).toFun q (volume.restrict O) +
            eLpNorm (w k).grad q (volume.restrict O)) ≤ C * (1 + 1) := by
            gcongr
            exacts [(hwb k).1, (hwb k).2]
        _ = C * 2 := by norm_num
  have hYeq : cube 1 (fun _ : Fin N => (1 : ℝ) / 2) = Y := rfl
  have hw' : ∀ k, HasWeakGrad (cube 1 (fun _ : Fin N => (1 : ℝ) / 2)) (Y.indicator (E k).toFun)
      (Y.indicator (E k).grad) := fun k => by
    rw [hYeq]
    exact HasWeakGrad.congr_ae_on hYm (E k).weak (indicator_ae_eq_restrict hYm).symm
      (indicator_ae_eq_restrict hYm).symm
  have hb1' : ∀ k, eLpNorm (Y.indicator (E k).toFun) q
      (volume.restrict (cube 1 (fun _ : Fin N => (1 : ℝ) / 2))) ≤ ENNReal.ofReal M := by
    rw [hYeq]; exact hb1
  have hb2' : ∀ k, eLpNorm (Y.indicator (E k).grad) q
      (volume.restrict (cube 1 (fun _ : Fin N => (1 : ℝ) / 2))) ≤ ENNReal.ofReal M := by
    rw [hYeq]; exact hb2
  obtain ⟨ψ, hψ, V, hVm, hVconv⟩ := rellich_cube (m := m) (p := r) (R := 1)
    (x₀ := fun _ : Fin N => (1 : ℝ) / 2) (M := M) hr1
    (fun k => Y.indicator (E k).toFun) (fun k => Y.indicator (E k).grad)
    (fun k => (memLp_indicator_iff_restrict hYm).2 (E k).memLp)
    (fun k => (memLp_indicator_iff_restrict (ε := Mat m N) hYm).2 (E k).memLp_grad) hw' hb1' hb2'
  rw [hYeq] at hVm hVconv
  refine ⟨ψ, hψ, V, hVm.mono_measure (Measure.restrict_mono hOY le_rfl), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hVconv (fun _ => bot_le)
    fun n => ?_
  have heq : (w (ψ n)).toFun - V =ᵐ[volume.restrict O]
      (fun k => Y.indicator (E k).toFun) (ψ n) - V := by
    filter_upwards [hEae (ψ n), ae_restrict_mem hOm] with y hy hyO
    simp only [Pi.sub_apply, indicator_of_mem (hOY hyO), hy]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hOY le_rfl)

/-- **The Poincaré–Wirtinger inequality on a connected bounded open set with Lipschitz boundary**
(`CitedPoincareWirtinger`), for `1 ≤ p < ∞`: compactness by extension to `W^{1,p}_0` of a cube
(`exists_extension_domain`) and Rellich (`rellich_W1p0`). -/
theorem citedPoincareWirtinger [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (hconn : IsConnected O)
    (hLip : HasLipschitzBoundary O) :
    ∃ C₁ : ℝ≥0, CitedPoincareWirtinger (m := m) p O C₁ := by
  obtain ⟨r, hr1, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ p = ENNReal.ofReal r :=
    ⟨p.toReal, by
      have h : (1 : ℝ≥0∞) ≤ p := Fact.out
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp h, (ENNReal.ofReal_toReal hp).symm⟩
  set q := ENNReal.ofReal r
  refine exists_poincareWirtinger_of_compact hr1 hOo hOb hconn fun w hwb => ?_
  obtain ⟨R, hOR⟩ := exists_closure_subset_cube hOb
  obtain ⟨C, hC, hext⟩ := exists_extension_domain (m := m) (p := q) ENNReal.ofReal_ne_top hOo hOb
    hLip hOR
  choose E hE0 hEae hEn hEg using fun n => hext (w n)
  have hW : ∀ n, ((E n).toFun, (E n).grad) ∈ W1p0 q (cube R 0) := fun n =>
    ⟨hE0 n, by simpa using (E n).memLp, by simpa using (E n).memLp_grad, (E n).weak⟩
  set M : ℝ := (C * 2).toReal
  have hM : C * 2 ≠ ⊤ := ENNReal.mul_ne_top hC (by simp)
  have hb : ∀ n, C * (eLpNorm (w n).toFun q (volume.restrict O) +
      eLpNorm (w n).grad q (volume.restrict O)) ≤ ENNReal.ofReal M := fun n => by
    rw [ENNReal.ofReal_toReal hM]
    calc C * (eLpNorm (w n).toFun q (volume.restrict O) +
          eLpNorm (w n).grad q (volume.restrict O)) ≤ C * (1 + 1) := by
          gcongr
          exacts [(hwb n).1, (hwb n).2]
      _ = C * 2 := by norm_num
  obtain ⟨φ, hφ, v, hv, hconv⟩ := rellich_W1p0 hr1 (fun n => ((E n).toFun, (E n).grad)) hW
    (fun n => (hEn n).trans (hb n)) (fun n => (hEg n).trans (hb n))
  refine ⟨φ, hφ, v, hv.mono_measure Measure.restrict_le_self, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
    fun n => ?_
  have heq : (w (φ n)).toFun - v =ᵐ[volume.restrict O] (E (φ n)).toFun - v :=
    (hEae (φ n)).symm.sub EventuallyEq.rfl
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end StochHomog
