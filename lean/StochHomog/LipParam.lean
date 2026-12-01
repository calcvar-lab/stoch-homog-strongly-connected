import StochHomog.Quasiconvex

/-!
# A Polish parametrization of `W^{1,∞}_0(Y)`

`W1inf0 Ycube` (Lipschitz maps vanishing off `Y = ]0,1[ᴺ`) is the range of a continuous
parametrization `lipDecode : ℕ × L₁ → (Sp N → Tgt m)`: `L₁` is the set of `1`-Lipschitz bounded
continuous maps on the closed cube `K = [0,1]ᴺ` vanishing on `K ∖ Y`, compact by Arzelà–Ascoli,
and `lipDecode (k, a) y = (k + 1) • a (clamp y)`, `clamp` the projection onto `K`.
-/

open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- The closed unit cube `[0,1]ᴺ`. -/
def Kcube (N : ℕ) : Set (Sp N) := Set.pi univ fun _ => Icc 0 1

theorem isCompact_Kcube : IsCompact (Kcube N) := isCompact_univ_pi fun _ => isCompact_Icc

instance : CompactSpace (Kcube N) := isCompact_iff_compactSpace.1 isCompact_Kcube

theorem Ycube_subset_Kcube : (Ycube : Set (Sp N)) ⊆ Kcube N := by
  intro y hy i _
  have := hy i (mem_univ i)
  simp only [mem_Ioo] at this
  simp only [mem_Icc]; constructor <;> linarith [this.1, this.2]

theorem mem_Ycube_iff {y : Sp N} : y ∈ (Ycube : Set (Sp N)) ↔ ∀ i, 0 < y i ∧ y i < 1 := by
  simp only [Ycube, cube, Set.mem_pi]
  constructor
  · intro h i
    have := h i (mem_univ i)
    simp only [mem_Ioo] at this
    constructor <;> linarith [this.1, this.2]
  · intro h i _
    have := h i
    simp only [mem_Ioo]
    constructor <;> linarith [this.1, this.2]

/-- The projection onto the closed cube. -/
def clamp (y : Sp N) : Sp N := fun i => max 0 (min (y i) 1)

theorem clamp_mem (y : Sp N) : clamp y ∈ Kcube N := fun i _ =>
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp_of_mem {y : Sp N} (hy : y ∈ Kcube N) : clamp y = y := by
  funext i
  have := hy i (mem_univ i)
  simp only [clamp, min_eq_left this.2, max_eq_right this.1]

theorem clamp_notMem_Ycube {y : Sp N} (hy : y ∉ (Ycube : Set (Sp N))) :
    clamp y ∉ (Ycube : Set (Sp N)) := by
  rw [mem_Ycube_iff] at hy ⊢
  push_neg at hy ⊢
  obtain ⟨i, hi⟩ := hy
  refine ⟨i, fun h0 => ?_⟩
  simp only [clamp] at h0 ⊢
  by_cases h : y i ≤ 0
  · have e : max 0 (min (y i) 1) = 0 := by rw [min_eq_left (by linarith), max_eq_left h]
    rw [e] at h0
    exact absurd h0 (lt_irrefl 0)
  · push_neg at h
    have h1 := hi h
    rw [min_eq_right h1, max_eq_right zero_le_one]

theorem lipschitzWith_clamp : LipschitzWith 1 (clamp : Sp N → Sp N) := by
  have key : ∀ a b : ℝ, |max 0 (min a 1) - max 0 (min b 1)| ≤ |a - b| := by
    intro a b
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs (min a 1) (min b 1) 0).trans ?_
    refine (abs_min_sub_min_le_max a 1 b 1).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq]
  exact (key (y i) (z i)).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist y z i)

theorem continuous_clamp : Continuous (clamp : Sp N → Sp N) := lipschitzWith_clamp.continuous

/-- `clamp` as a map into the closed cube. -/
def clampK (y : Sp N) : Kcube N := ⟨clamp y, clamp_mem y⟩

theorem lipschitzWith_clampK : LipschitzWith 1 (clampK : Sp N → Kcube N) :=
  LipschitzWith.of_dist_le_mul fun y z => by
    rw [Subtype.dist_eq]; exact lipschitzWith_clamp.dist_le_mul y z

/-- The `1`-Lipschitz maps on the closed cube vanishing off `Y`. -/
def L1 (N m : ℕ) : Set (Kcube N →ᵇ Tgt m) :=
  {a | LipschitzWith 1 a ∧ ∀ y : Kcube N, (y : Sp N) ∉ (Ycube : Set (Sp N)) → a y = 0}

theorem isClosed_L1 : IsClosed (L1 N m) := by
  have h1 : {a : Kcube N →ᵇ Tgt m | LipschitzWith 1 a} =
      ⋂ y : Kcube N, ⋂ z : Kcube N, {a | dist (a y) (a z) ≤ dist y z} := by
    ext a
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h y z; simpa using h.dist_le_mul y z
    · intro h; exact LipschitzWith.of_dist_le_mul fun y z => by simpa using h y z
  have h2 : {a : Kcube N →ᵇ Tgt m | ∀ y : Kcube N, (y : Sp N) ∉ (Ycube : Set (Sp N)) → a y = 0} =
      ⋂ y : Kcube N, ⋂ (_ : (y : Sp N) ∉ (Ycube : Set (Sp N))), {a | a y = 0} := by
    ext a; simp
  rw [show L1 N m = {a : Kcube N →ᵇ Tgt m | LipschitzWith 1 a} ∩
    {a | ∀ y : Kcube N, (y : Sp N) ∉ (Ycube : Set (Sp N)) → a y = 0} from rfl, h1, h2]
  refine IsClosed.inter (isClosed_iInter fun y => isClosed_iInter fun z => ?_)
    (isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
  · exact isClosed_le ((continuous_eval_const y).dist (continuous_eval_const z)) continuous_const
  · exact isClosed_eq (continuous_eval_const y) continuous_const

theorem norm_le_one_of_mem_L1 [NeZero N] {a : Kcube N →ᵇ Tgt m} (ha : a ∈ L1 N m)
    (y : Kcube N) : ‖a y‖ ≤ 1 := by
  set z : Sp N := Function.update (y : Sp N) 0 0
  have hz : z ∈ Kcube N := by
    intro i _
    by_cases hi : i = 0
    · subst hi; simp [z]
    · simp only [z, Function.update_of_ne hi]; exact y.2 i (mem_univ i)
  have hzY : z ∉ (Ycube : Set (Sp N)) := by
    rw [mem_Ycube_iff]; push_neg; exact ⟨0, fun h => by simp [z] at h⟩
  have h0 := ha.2 ⟨z, hz⟩ hzY
  have hd : dist y ⟨z, hz⟩ ≤ 1 := by
    rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
    intro i
    by_cases hi : i = 0
    · subst hi
      have := y.2 0 (mem_univ 0)
      simp only [z, Function.update_self, Real.dist_eq, sub_zero, abs_le]
      constructor <;> linarith [this.1, this.2]
    · simp [z, Function.update_of_ne hi]
  calc ‖a y‖ = dist (a y) (a ⟨z, hz⟩) := by rw [h0, dist_zero_right]
    _ ≤ 1 * dist y ⟨z, hz⟩ := by simpa using ha.1.dist_le_mul y ⟨z, hz⟩
    _ ≤ 1 := by linarith

theorem isCompact_L1 [NeZero N] : IsCompact (L1 N m) := by
  refine arzela_ascoli₂ (closedBall (0 : Tgt m) 1) (isCompact_closedBall 0 1) _ isClosed_L1
    (fun a y ha => mem_closedBall_zero_iff.2 (norm_le_one_of_mem_L1 ha y)) ?_
  exact (LipschitzWith.uniformEquicontinuous _ 1 fun a => a.2.1).equicontinuous

instance [NeZero N] : CompactSpace (L1 N m) := isCompact_iff_compactSpace.1 isCompact_L1

/-- The parameter space. -/
abbrev LipParam (N m : ℕ) := ℕ × L1 N m

/-- The decoding map `(k, a) ↦ (k + 1) • a ∘ clamp`. -/
def lipDecode (θ : LipParam N m) (y : Sp N) : Tgt m :=
  ((θ.1 : ℝ) + 1) • (θ.2 : Kcube N →ᵇ Tgt m) (clampK y)

theorem continuous_lipDecode : Continuous (Function.uncurry (lipDecode (N := N) (m := m))) := by
  have h1 : Continuous fun p : LipParam N m × Sp N => ((p.1.1 : ℝ) + 1) :=
    (continuous_of_discreteTopology.comp (continuous_fst.comp continuous_fst)).add continuous_const
  have h2 : Continuous fun p : LipParam N m × Sp N =>
      (p.1.2 : Kcube N →ᵇ Tgt m) (clampK p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (lipschitzWith_clampK.continuous.comp continuous_snd))
  exact h1.smul h2

theorem lipDecode_mem (θ : LipParam N m) :
    lipDecode θ ∈ (W1inf0 Ycube : Set (Sp N → Tgt m)) := by
  refine ⟨⟨((θ.1 : ℝ) + 1).toNNReal, LipschitzWith.of_dist_le_mul fun y z => ?_⟩, fun y hy => ?_⟩
  · simp only [lipDecode, dist_eq_norm, ← smul_sub, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.coe_toNNReal _ (by positivity)]
    gcongr
    calc ‖(θ.2 : Kcube N →ᵇ Tgt m) (clampK y) - (θ.2 : Kcube N →ᵇ Tgt m) (clampK z)‖
        = dist ((θ.2 : Kcube N →ᵇ Tgt m) (clampK y)) ((θ.2 : Kcube N →ᵇ Tgt m) (clampK z)) :=
          (dist_eq_norm _ _).symm
      _ ≤ 1 * dist (clampK y) (clampK z) := θ.2.2.1.dist_le_mul _ _
      _ ≤ 1 * (1 * dist y z) := by gcongr; exact lipschitzWith_clampK.dist_le_mul y z
      _ = ‖y - z‖ := by rw [one_mul, one_mul, dist_eq_norm]
  · simp only [lipDecode]
    rw [θ.2.2.2 (clampK y) (clamp_notMem_Ycube hy), smul_zero]

theorem exists_lipDecode_eq [NeZero N] {φ : Sp N → Tgt m}
    (hφ : φ ∈ (W1inf0 Ycube : Set (Sp N → Tgt m))) : ∃ θ : LipParam N m, lipDecode θ = φ := by
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  set k : ℕ := ⌈(K : ℝ)⌉₊
  set c : ℝ := (k : ℝ) + 1
  have hc : 0 < c := by positivity
  have hKc : (K : ℝ) ≤ c := (Nat.le_ceil _).trans (by linarith)
  set a : Kcube N →ᵇ Tgt m := mkOfCompact ⟨fun y => c⁻¹ • φ y,
    (hK.continuous.comp continuous_subtype_val).const_smul c⁻¹⟩
  have ha : a ∈ L1 N m := by
    refine ⟨LipschitzWith.of_dist_le_mul fun y z => ?_, fun y hy => ?_⟩
    · simp only [a, mkOfCompact_apply, ContinuousMap.coe_mk, dist_eq_norm, ← smul_sub, norm_smul]
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), NNReal.coe_one, one_mul]
      have h := hK.dist_le_mul y z
      rw [dist_eq_norm, dist_eq_norm] at h
      rw [Subtype.dist_eq, dist_eq_norm]
      calc c⁻¹ * ‖φ y - φ z‖ ≤ c⁻¹ * (K * ‖(y : Sp N) - z‖) := by gcongr
        _ ≤ c⁻¹ * (c * ‖(y : Sp N) - z‖) := by gcongr
        _ = ‖(y : Sp N) - z‖ := by field_simp
    · simp only [a, mkOfCompact_apply, ContinuousMap.coe_mk, h0 _ hy, smul_zero]
  refine ⟨(k, ⟨a, ha⟩), funext fun y => ?_⟩
  simp only [lipDecode, a, mkOfCompact_apply, ContinuousMap.coe_mk, clampK, smul_smul]
  rw [show ((k : ℝ) + 1) * c⁻¹ = 1 from mul_inv_cancel₀ hc.ne', one_smul]
  by_cases hy : y ∈ Kcube N
  · rw [clamp_of_mem hy]
  · have hyY : y ∉ (Ycube : Set (Sp N)) := fun h => hy (Ycube_subset_Kcube h)
    rw [h0 _ hyY, h0 _ (clamp_notMem_Ycube hyY)]

/-- **`𝒵L` as an infimum over the Polish parameter space.** -/
theorem Zenv_eq_iInf_lipParam [NeZero N] (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (ξ : Mat m N) :
    Zenv L x ξ = ⨅ θ : LipParam N m, ∫⁻ y in Ycube, L x (ξ + fderiv ℝ (lipDecode θ) y) := by
  refine le_antisymm (le_iInf fun θ => iInf₂_le (lipDecode θ) (lipDecode_mem θ)) ?_
  refine le_iInf₂ fun φ hφ => ?_
  obtain ⟨θ, rfl⟩ := exists_lipDecode_eq hφ
  exact iInf_le _ θ

end StochHomog
