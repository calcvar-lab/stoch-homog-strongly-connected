import Homogenization.Basic

/-!
# Random perforations (§3.2 of the paper)

Formalization of the random perforated sets `E(ω)` and `O_ε(ω)` of §3.2 of
`Stoch-Homog-connect-sets` (Anza Hafsa, Leghmizi, Mandallena), and of
Lemma `Lemma-Random-Grid-Stationarity` (Lemma 3.12) and Lemma `Lemma-Oeps-Properties`
(Lemma 3.11).

## Conventions

* `ℝᴺ` is `Sp N = Fin N → ℝ` with the sup norm (convention of the library `Homogenization`).
  The boundary layer `B_ε` of Lemma 3.11 is defined, as in the paper, with the **Euclidean**
  distance to `∂O` and the width `√N ε`: `toE` is the identity map `ℝᴺ → EuclideanSpace ℝ (Fin N)`.
* As in the paper, the holes `H(ω)` are subsets of `Y = [0,1[ᴺ` (`H : Ω ⇉ Y`).
* Only the action law `T_z ∘ T_{z'} = T_{z+z'}` of the dynamical system is used here.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ} {Ω : Type*}

/-- The integer vector `z ∈ ℤᴺ` seen in `ℝᴺ`. -/
def zcast (z : Fin N → ℤ) : Sp N := fun i => (z i : ℝ)

@[simp] theorem zcast_apply (z : Fin N → ℤ) (i : Fin N) : zcast z i = (z i : ℝ) := rfl

theorem zcast_add (z z' : Fin N → ℤ) : zcast (z + z') = zcast z + zcast z' := by
  funext i; simp [zcast]

theorem zcast_sub (z z' : Fin N → ℤ) : zcast (z - z') = zcast z - zcast z' := by
  funext i; simp [zcast]

/-- A (discrete) action of `ℤᴺ` on `Ω`: `T_z ∘ T_{z'} = T_{z+z'}`. -/
structure ZAction (Ω : Type*) (N : ℕ) where
  /-- The transformation `T_z`. -/
  T : (Fin N → ℤ) → Ω → Ω
  /-- The group property. -/
  T_add : ∀ z z' ω, T z (T z' ω) = T (z + z') ω

/-- The unit cell `Y = [0,1[ᴺ`. -/
def Ycell : Set (Sp N) := {y | ∀ i, 0 ≤ y i ∧ y i < 1}

/-- The random perforated set `E(ω) = ℝᴺ ∖ ⋃_{z ∈ ℤᴺ} (z + cl H(T_z ω))`, eq. (3.2). -/
def E (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) : Set (Sp N) :=
  (⋃ z : Fin N → ℤ, (fun y => y + zcast z) '' closure (H (A.T z ω)))ᶜ

theorem mem_E {A : ZAction Ω N} {H : Ω → Set (Sp N)} {ω : Ω} {x : Sp N} :
    x ∈ E A H ω ↔ ∀ z : Fin N → ℤ, x - zcast z ∉ closure (H (A.T z ω)) := by
  simp only [E, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
  constructor
  · intro h z hz
    exact h z (x - zcast z) hz (by abel)
  · intro h z y hy hyx
    apply h z
    rw [← hyx]; simpa using hy

/-- **Lemma 3.12** (`Lemma-Random-Grid-Stationarity`): `E(T_z ω) = E(ω) - z`, i.e.
`𝟙_{E(ω)}(x + z) = 𝟙_{E(T_z ω)}(x)`. -/
theorem E_stationary (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (z : Fin N → ℤ) :
    E A H (A.T z ω) = (fun x => x + zcast z) ⁻¹' E A H ω := by
  ext x
  simp only [mem_preimage, mem_E]
  constructor
  · intro h z'
    have := h (z' - z)
    rw [A.T_add, sub_add_cancel, zcast_sub] at this
    convert this using 2
    abel
  · intro h z'
    have := h (z' + z)
    rw [← A.T_add, zcast_add] at this
    convert this using 2
    abel

/-- The hole of the cell `ε(z + Y)`: `ε (z + cl H(T_z ω))`. -/
def hole (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) (z : Fin N → ℤ) :
    Set (Sp N) :=
  {x | ε⁻¹ • x - zcast z ∈ closure (H (A.T z ω))}

/-- The scaled set `ε E(ω) = {x : x/ε ∈ E(ω)}`. -/
def scaledE (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) : Set (Sp N) :=
  {x | ε⁻¹ • x ∈ E A H ω}

theorem scaledE_eq (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) :
    scaledE A H ω ε = (⋃ z, hole A H ω ε z)ᶜ := by
  ext x
  simp [scaledE, hole, mem_E]

/-- The cell `ε(z + Y)`. -/
def cell (ε : ℝ) (z : Fin N → ℤ) : Set (Sp N) :=
  {x | ∀ i, ε * z i ≤ x i ∧ x i < ε * (z i + 1)}

/-- The indices of the cells at the scale `ε` contained in `O`. -/
def Zeps (O : Set (Sp N)) (ε : ℝ) : Set (Fin N → ℤ) := {z | cell ε z ⊆ O}

/-- The perforated domain `O_ε(ω) = O ∖ ⋃_{z ∈ Z_ε} ε(z + cl H(T_z ω))`, eq. (3.3). -/
def Oeps (O : Set (Sp N)) (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) :
    Set (Sp N) :=
  O \ ⋃ z ∈ Zeps O ε, hole A H ω ε z

/-- `x ∈ ℝᴺ` seen in the Euclidean space `ℝᴺ`. -/
def toE (x : Sp N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x

/-- The Euclidean distance from `x` to `∂O`. -/
noncomputable def distBdry (O : Set (Sp N)) (x : Sp N) : ℝ := infDist (toE x) (toE '' frontier O)

/-- The boundary layer `B_ε = {x ∈ O : dist(x, ∂O) ≤ √N ε}` of Lemma 3.11. -/
def Blayer (O : Set (Sp N)) (ε : ℝ) : Set (Sp N) :=
  {x | x ∈ O ∧ distBdry O x ≤ Real.sqrt N * ε}

theorem continuous_toE : Continuous (toE (N := N)) := PiLp.continuous_toLp 2 _

theorem continuous_distBdry (O : Set (Sp N)) : Continuous (distBdry O) :=
  (continuous_infDist_pt _).comp continuous_toE

/-- The closed cell `ε(z + [0,1]ᴺ)`. -/
def closedCell (ε : ℝ) (z : Fin N → ℤ) : Set (Sp N) :=
  {x | ∀ i, ε * z i ≤ x i ∧ x i ≤ ε * (z i + 1)}

/-- A point of a hole lies in the corresponding closed cell, since `H(ω) ⊂ Y`. -/
theorem mem_closedCell_of_mem_hole {A : ZAction Ω N} {H : Ω → Set (Sp N)}
    (hHY : ∀ ω, H ω ⊆ Ycell) {ω : Ω} {ε : ℝ} (hε : 0 < ε) {z : Fin N → ℤ}
    {x : Sp N} (hx : x ∈ hole A H ω ε z) : x ∈ closedCell ε z := by
  have hcl : closure (H (A.T z ω)) ⊆ {y : Sp N | ∀ i, 0 ≤ y i ∧ y i ≤ 1} := by
    refine closure_minimal (fun y hy i => ⟨(hHY _ hy i).1, (hHY _ hy i).2.le⟩) ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have hY := hcl hx
  intro i
  obtain ⟨h0, h1⟩ := hY i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zcast_apply] at h0 h1
  constructor
  · have : (z i : ℝ) ≤ ε⁻¹ * x i := by linarith
    have := mul_le_mul_of_nonneg_left this hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this
  · have : ε⁻¹ * x i ≤ z i + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this

/-- The Euclidean distance between two points of the closed cell `ε(z+Ȳ)` is at most its
diameter `√N ε`. -/
theorem dist_toE_le_of_mem_closedCell {ε : ℝ} (hε : 0 < ε) {z : Fin N → ℤ} {x y : Sp N}
    (hx : x ∈ closedCell ε z) (hy : y ∈ closedCell ε z) :
    dist (toE x) (toE y) ≤ Real.sqrt N * ε := by
  rw [EuclideanSpace.dist_eq]
  have hle : ∀ i, dist (toE x i) (toE y i) ^ 2 ≤ ε ^ 2 := by
    intro i
    have : dist (toE x i) (toE y i) ≤ ε := by
      simp only [toE, PiLp.toLp_apply, Real.dist_eq, abs_le]
      obtain ⟨hx0, hx1⟩ := hx i
      obtain ⟨hy0, hy1⟩ := hy i
      constructor <;> nlinarith
    exact pow_le_pow_left₀ dist_nonneg this 2
  calc Real.sqrt (∑ i, dist (toE x i) (toE y i) ^ 2) ≤ Real.sqrt (∑ _i : Fin N, ε ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hle i)
    _ = Real.sqrt N * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hε.le]

/-- A segment joining a point of the open set `O` to a point outside `O` meets `∂O`. -/
theorem exists_mem_segment_frontier {O : Set (Sp N)} (hO : IsOpen O) {x y : Sp N}
    (hx : x ∈ O) (hy : y ∉ O) : ∃ x' ∈ segment ℝ x y, x' ∈ frontier O := by
  by_contra h
  push Not at h
  have hS : segment ℝ x y ⊆ O ∪ (closure O)ᶜ := by
    intro w hw
    by_cases hwO : w ∈ O
    · exact Or.inl hwO
    · right
      intro hwc
      exact h w hw (show w ∈ closure O \ interior O by rw [hO.interior_eq]; exact ⟨hwc, hwO⟩)
  have hdisj : Disjoint O (closure O)ᶜ := Disjoint.mono_left subset_closure disjoint_compl_right
  rcases IsPreconnected.subset_or_subset hO isClosed_closure.isOpen_compl hdisj hS
      (convex_segment x y).isPreconnected with h1 | h1
  · exact hy (h1 (right_mem_segment ℝ x y))
  · exact h1 (left_mem_segment ℝ x y) (subset_closure hx)

/-- On a segment `[x, y]`, the Euclidean distance to `x` is at most `|x - y|`. -/
theorem dist_toE_le_of_mem_segment {x y x' : Sp N} (h : x' ∈ segment ℝ x y) :
    dist (toE x) (toE x') ≤ dist (toE x) (toE y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have ha' : a = 1 - b := by linarith
  have hxx : x - (a • x + b • y) = b • (x - y) := by
    rw [ha', sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, toE, toE, toE, ← WithLp.toLp_sub, ← WithLp.toLp_sub, hxx,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hb1

/-! ### Lemma 3.11 (`Lemma-Oeps-Properties`) -/

/-- **Lemma 3.11(b)**: `O ∩ εE(ω) ⊂ O_ε(ω)`. -/
theorem inter_scaledE_subset_Oeps (O : Set (Sp N)) (A : ZAction Ω N) (H : Ω → Set (Sp N))
    (ω : Ω) (ε : ℝ) : O ∩ scaledE A H ω ε ⊆ Oeps O A H ω ε := by
  intro x ⟨hxO, hxE⟩
  rw [scaledE_eq] at hxE
  refine ⟨hxO, ?_⟩
  simp only [mem_iUnion, not_exists]
  intro z _ hz
  exact hxE (mem_iUnion.2 ⟨z, hz⟩)

/-- **Lemma 3.11(c)**: `O_ε(ω) ∖ εE(ω) ⊂ B_ε`. -/
theorem Oeps_diff_scaledE_subset {O : Set (Sp N)} (hO : IsOpen O) (A : ZAction Ω N)
    (H : Ω → Set (Sp N)) (hHY : ∀ ω, H ω ⊆ Ycell) (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    Oeps O A H ω ε \ scaledE A H ω ε ⊆ Blayer O ε := by
  intro x ⟨⟨hxO, hxnot⟩, hxE⟩
  rw [scaledE_eq, notMem_compl_iff, mem_iUnion] at hxE
  obtain ⟨z, hz⟩ := hxE
  have hzZ : z ∉ Zeps O ε := by
    intro hzZ
    exact hxnot (mem_iUnion₂.2 ⟨z, hzZ, hz⟩)
  have hxc : x ∈ closedCell ε z := mem_closedCell_of_mem_hole hHY hε hz
  simp only [Zeps, mem_ofPred_eq, not_subset] at hzZ
  obtain ⟨y, hyc, hyO⟩ := hzZ
  have hyc' : y ∈ closedCell ε z := fun i => ⟨(hyc i).1, (hyc i).2.le⟩
  obtain ⟨x', hx'S, hx'F⟩ := exists_mem_segment_frontier hO hxO hyO
  refine ⟨hxO, ?_⟩
  calc distBdry O x ≤ dist (toE x) (toE x') := infDist_le_dist_of_mem (mem_image_of_mem _ hx'F)
    _ ≤ dist (toE x) (toE y) := dist_toE_le_of_mem_segment hx'S
    _ ≤ Real.sqrt N * ε := dist_toE_le_of_mem_closedCell hε hxc hyc'

/-- **Lemma 3.11(d)**: if `dist(U, ∂O) > √N ε` then `O_ε(ω) ∩ U = εE(ω) ∩ U`. (The hypothesis
is written pointwise, `dist(x, ∂O) > √N ε` for all `x ∈ U`, which is implied by
`dist(U, ∂O) > √N ε`.) -/
theorem Oeps_inter_eq {O : Set (Sp N)} (hO : IsOpen O) (A : ZAction Ω N) (H : Ω → Set (Sp N))
    (hHY : ∀ ω, H ω ⊆ Ycell) (ω : Ω) {ε : ℝ} (hε : 0 < ε) {U : Set (Sp N)}
    (hUO : U ⊆ O) (hU : ∀ x ∈ U, Real.sqrt N * ε < distBdry O x) :
    Oeps O A H ω ε ∩ U = scaledE A H ω ε ∩ U := by
  apply Subset.antisymm
  · intro x ⟨hx, hxU⟩
    refine ⟨?_, hxU⟩
    by_contra hxE
    have := Oeps_diff_scaledE_subset hO A H hHY ω hε ⟨hx, hxE⟩
    exact absurd this.2 (not_le.2 (hU x hxU))
  · intro x ⟨hxE, hxU⟩
    exact ⟨inter_scaledE_subset_Oeps O A H ω ε ⟨hUO hxU, hxE⟩, hxU⟩

theorem Blayer_mono (O : Set (Sp N)) {ε ε' : ℝ} (h : ε ≤ ε') : Blayer O ε ⊆ Blayer O ε' :=
  fun _ hx => ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))⟩

theorem measurableSet_Blayer {O : Set (Sp N)} (hO : IsOpen O) (ε : ℝ) :
    MeasurableSet (Blayer O ε) :=
  hO.measurableSet.inter (isClosed_le (continuous_distBdry O) continuous_const).measurableSet

/-- `dist(x, ∂O) > 0` for `x ∈ O`, when `O` is a bounded open set. -/
theorem distBdry_pos [NeZero N] {O : Set (Sp N)} (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    {x : Sp N} (hx : x ∈ O) : 0 < distBdry O x := by
  have hne : O ≠ univ := by
    intro h
    exact NormedSpace.unbounded_univ ℝ (Sp N) (h ▸ hOb)
  have hF : (frontier O).Nonempty := nonempty_frontier_iff.2 ⟨⟨x, hx⟩, hne⟩
  have hcpt : IsCompact (toE '' frontier O) :=
    (hOb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).image continuous_toE
  have hxF : toE x ∉ toE '' frontier O := by
    rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := by
      have := congrArg (WithLp.ofLp) hyx
      simpa [toE] using this
    rw [hyx', hO.frontier_eq] at hy
    exact hy.2 hx
  exact (hcpt.isClosed.notMem_iff_infDist_pos (hF.image _)).1 hxF

/-- **Lemma 3.11(a)**: `lim_{ε→0} 𝓛ᴺ(B_ε) = 0`. -/
theorem tendsto_volume_Blayer [NeZero N] {O : Set (Sp N)} (hO : IsOpen O)
    (hOb : Bornology.IsBounded O) :
    Tendsto (fun ε => volume (Blayer O ε)) (𝓝[>] 0) (𝓝 0) := by
  have hfin : volume O ≠ ∞ := hOb.measure_lt_top.ne
  -- the sets `B_{1/(n+1)}` decrease to `∅`
  set s : ℕ → Set (Sp N) := fun n => Blayer O (1 / ((n : ℝ) + 1)) with hs
  have hanti : Antitone s := by
    intro n n' hnn'
    apply Blayer_mono
    gcongr
  have hinter : (⋂ n, s n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : x ∈ O
    · have hpos : 0 < distBdry O x / Real.sqrt N :=
        div_pos (distBdry_pos hO hOb hx) (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, fun h => absurd h.2 (not_le.2 ?_)⟩
      have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
      rw [lt_div_iff₀ hN] at hn
      linarith
    · exact ⟨0, fun h => hx h.1⟩
  have hlim : Tendsto (fun n => volume (s n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := volume)
      (fun n => (measurableSet_Blayer hO _).nullMeasurableSet) hanti
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono fun _ h => h.1)⟩
    rwa [hinter, measure_empty] at this
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hlim e he).exists_forall_of_atTop
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  exact (measure_mono (Blayer_mono O hε.2.le)).trans (hn n le_rfl)

end StochHomog
