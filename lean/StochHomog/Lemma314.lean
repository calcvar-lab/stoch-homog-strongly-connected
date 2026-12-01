import StochHomog.Ergodic
import StochHomog.DensityCubes

/-!
# Lemma 3.15 (`Lemma-Random-Grid`), condition (C₁)

Under (H₁) and the consequences (a), (c) of (H₀) (Remark 3.9), the random perforated sets
`O_ε(ω)` satisfy (C₁) with `ϱ(ω) = 𝔼^𝓘[𝓛ᴺ(]0,1[ᴺ ∩ E(·))](ω) = 1 - 𝔼^𝓘[𝓛ᴺ(H(·))](ω)`.

The proof follows the paper: the process `𝒮_E(A)(ω) = 𝓛ᴺ(A ∩ E(ω))` is subadditive (in fact
additive) and covariant (Lemma 3.12), the subadditive ergodic theorem gives the limit on cubes,
which is computed with `𝔼^𝓘(X ∘ T_z) = 𝔼^𝓘(X)`; Lemma 3.11 compares `O_ε(ω)` with `εE(ω)`, and the
density argument (`hasDensity_of_cubes`) concludes.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The process `𝒮_E(A)(ω) = 𝓛ᴺ(A ∩ E(ω))`, eq. (3.19) (`Def-OF-S-E`). -/
noncomputable def SE (S : DynSystem P N) (H : Ω → Set (Sp N)) (A : Set (Sp N)) (ω : Ω) : ℝ :=
  volume.real (A ∩ E S.toZAction H ω)

/-- Remark 3.10: by (H₁), `(ω,x) ↦ 𝟙_{E(ω)}(x)` is measurable. -/
theorem measurableSet_graph_E (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)}) :
    MeasurableSet {q : Ω × Sp N | q.2 ∈ E S.toZAction H q.1} := by
  have heq : {q : Ω × Sp N | q.2 ∈ E S.toZAction H q.1} =
      (⋃ z : Fin N → ℤ, (fun q : Ω × Sp N => (S.T z q.1, q.2 - zcast z)) ⁻¹'
        {q : Ω × Sp N | q.2 ∈ closure (H q.1)})ᶜ := by
    ext q
    simp only [mem_setOf_eq, mem_E, mem_compl_iff, mem_iUnion, mem_preimage, not_exists]
  rw [heq]
  refine (MeasurableSet.iUnion fun z => ?_).compl
  exact hH1.preimage (((S.measurable_T z).comp measurable_fst).prodMk
    (measurable_snd.sub_const _))

theorem measurable_SE (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)}) {A : Set (Sp N)}
    (hA : MeasurableSet A) : Measurable (SE S H A) := by
  have hs : MeasurableSet ({q : Ω × Sp N | q.2 ∈ A} ∩ {q | q.2 ∈ E S.toZAction H q.1}) :=
    (measurable_snd hA).inter (measurableSet_graph_E S hH1)
  have h := measurable_measure_prodMk_left (ν := (volume : Measure (Sp N))) hs
  have heq : SE S H A = fun ω => (volume (Prod.mk ω ⁻¹'
      ({q : Ω × Sp N | q.2 ∈ A} ∩ {q | q.2 ∈ E S.toZAction H q.1}))).toReal := by
    funext ω; rfl
  rw [heq]
  exact h.ennreal_toReal

/-- `𝒮_E` is a subadditive process (`Def-Subadditive-Process`). -/
theorem isSubadditiveProcess_SE [IsProbabilityMeasure P] (S : DynSystem P N)
    {H : Ω → Set (Sp N)} (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)}) :
    IsSubadditiveProcess S (SE S H) := by
  have hle : ∀ A : Set (Sp N), Bornology.IsBounded A → ∀ ω, 0 ≤ SE S H A ω ∧
      SE S H A ω ≤ volume.real A := fun A hA ω =>
    ⟨measureReal_nonneg, measureReal_mono inter_subset_left hA.measure_lt_top.ne⟩
  refine ⟨fun A hAo hAb => ?_, Eventually.of_forall fun ω A B C hAo hAb hBo hCo hBA hCA _ hnull => ?_,
    Eventually.of_forall fun ω A hAo hAb z => ?_,
    ⟨1, one_pos, Eventually.of_forall fun ω A hAo hAb => ?_⟩⟩
  · refine Integrable.of_bound (measurable_SE S hH1 hAo.measurableSet).aestronglyMeasurable
      (volume.real A) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hle A hAb ω).1]
    exact (hle A hAb ω).2
  · have hfin : ∀ T : Set (Sp N), T ⊆ A → volume T ≠ ⊤ := fun T hT =>
      ((measure_mono hT).trans_lt hAb.measure_lt_top).ne
    simp only [SE]
    calc volume.real (A ∩ E S.toZAction H ω)
        ≤ volume.real ((B ∩ E S.toZAction H ω) ∪ (C ∩ E S.toZAction H ω) ∪ (A \ (B ∪ C))) := by
          refine measureReal_mono (fun y hy => ?_) ?_
          · by_cases hyB : y ∈ B
            · exact Or.inl (Or.inl ⟨hyB, hy.2⟩)
            by_cases hyC : y ∈ C
            · exact Or.inl (Or.inr ⟨hyC, hy.2⟩)
            · exact Or.inr ⟨hy.1, fun h => h.elim hyB hyC⟩
          · exact measure_ne_top_of_subset (union_subset (union_subset
              (inter_subset_left.trans hBA) (inter_subset_left.trans hCA)) sdiff_subset)
              (hfin A le_rfl)
      _ ≤ volume.real ((B ∩ E S.toZAction H ω) ∪ (C ∩ E S.toZAction H ω)) +
            volume.real (A \ (B ∪ C)) := measureReal_union_le _ _
      _ ≤ volume.real (B ∩ E S.toZAction H ω) + volume.real (C ∩ E S.toZAction H ω) +
            volume.real (A \ (B ∪ C)) := by gcongr; exact measureReal_union_le _ _
      _ = _ := by rw [measureReal_def (s := A \ (B ∪ C)), hnull, ENNReal.toReal_zero, add_zero]
  · simp only [SE]
    rw [E_stationary S.toZAction H ω z]
    have h1 : (fun x => x + zcast z) ⁻¹' ((fun x => x + zcast z) '' A ∩ E S.toZAction H ω) =
        A ∩ (fun x => x + zcast z) ⁻¹' E S.toZAction H ω := by
      rw [preimage_inter, preimage_image_eq _ (add_left_injective _)]
    rw [← h1, measureReal_def, measureReal_def, measure_preimage_add_right]
  · exact ⟨(hle A hAb ω).1, by rw [one_mul]; exact (hle A hAb ω).2⟩

/-! ### `]0,k[ᴺ` is the union of `kᴺ` unit cells, up to a null set -/

/-- The indices `{0,…,k-1}ᴺ`. -/
noncomputable def boxK (k : ℕ) : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) k

theorem card_boxK (k : ℕ) : (boxK (N := N) k).card = k ^ N := by
  rw [boxK, Fintype.card_piFinset]
  simp

/-- The cell `z + ]0,1[ᴺ`. -/
def unitCell (z : Fin N → ℤ) : Set (Sp N) := (fun x => x + zcast z) '' cubeK 1

theorem mem_unitCell {z : Fin N → ℤ} {x : Sp N} :
    x ∈ unitCell z ↔ ∀ i, (z i : ℝ) < x i ∧ x i < z i + 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have := hy i (mem_univ i)
    simp only [cubeK, mem_Ioo] at this
    simp only [Pi.add_apply, zcast_apply]
    constructor <;> linarith [this.1, this.2]
  · intro h
    refine ⟨x - zcast z, fun i _ => ?_, by simp⟩
    simp only [cubeK, mem_Ioo, Pi.sub_apply, zcast_apply]
    constructor <;> linarith [(h i).1, (h i).2]

theorem isOpen_unitCell (z : Fin N → ℤ) : IsOpen (unitCell z) := by
  have : unitCell z = (fun x => x - zcast z) ⁻¹' cubeK 1 := by
    ext x
    rw [mem_unitCell, mem_preimage]
    simp only [cubeK, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Pi.sub_apply,
      zcast_apply]
    constructor
    · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
    · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
  rw [this]; exact (isOpen_cube _ _).preimage (continuous_id.sub continuous_const)

theorem unitCell_disjoint {z z' : Fin N → ℤ} (h : z ≠ z') : Disjoint (unitCell z) (unitCell z') := by
  refine Set.disjoint_left.2 fun x hx hx' => h ?_
  funext i
  have h1 := (mem_unitCell.1 hx) i
  have h2 := (mem_unitCell.1 hx') i
  have a1 : z i < z' i + 1 := by exact_mod_cast (show (z i : ℝ) < z' i + 1 by linarith [h1.1, h2.2])
  have a2 : z' i < z i + 1 := by exact_mod_cast (show (z' i : ℝ) < z i + 1 by linarith [h2.1, h1.2])
  omega

theorem unitCell_subset {k : ℕ} {z : Fin N → ℤ} (hz : z ∈ boxK k) :
    unitCell z ⊆ cubeK (k : ℝ) := by
  intro x hx i _
  have h := (mem_unitCell.1 hx) i
  have hz' := Fintype.mem_piFinset.1 hz i
  rw [Finset.mem_Ico] at hz'
  have h0 : (0 : ℝ) ≤ z i := by exact_mod_cast hz'.1
  have hk : (z i : ℝ) + 1 ≤ k := by exact_mod_cast (show z i + 1 ≤ (k : ℤ) by omega)
  simp only [mem_Ioo]
  constructor <;> linarith [h.1, h.2]

/-- The grid hyperplanes `{x : ∃ i, x_i ∈ ℤ}` are `𝓛ᴺ`-null. -/
theorem volume_grid_null : volume {x : Sp N | ∃ i, ∃ j : ℤ, x i = j} = 0 := by
  have : {x : Sp N | ∃ i, ∃ j : ℤ, x i = j} = ⋃ i, ⋃ j : ℤ, {x : Sp N | x i = j} := by
    ext x; simp
  rw [this]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane _ i _

theorem cubeK_diff_subset (k : ℕ) :
    cubeK (k : ℝ) \ ⋃ z ∈ boxK (N := N) k, unitCell z ⊆ {x : Sp N | ∃ i, ∃ j : ℤ, x i = j} := by
  intro x ⟨hx, hnot⟩
  by_contra hgrid
  simp only [mem_setOf_eq, not_exists] at hgrid
  apply hnot
  refine mem_iUnion₂.2 ⟨fun i => ⌊x i⌋, ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
    · have := (hx i (mem_univ i)).1
      exact Int.floor_nonneg.2 (by linarith)
    · have := (hx i (mem_univ i)).2
      exact Int.floor_lt.2 (by push_cast; linarith)
  · refine mem_unitCell.2 fun i => ⟨?_, Int.lt_floor_add_one _⟩
    exact lt_of_le_of_ne (Int.floor_le _) fun h => hgrid i ⌊x i⌋ h.symm

/-- `𝓛ᴺ(]0,k[ᴺ ∩ F) = ∑_{z ∈ {0,…,k-1}ᴺ} 𝓛ᴺ((z + ]0,1[ᴺ) ∩ F)`. -/
theorem volume_cubeK_inter (k : ℕ) {F : Set (Sp N)} (hF : MeasurableSet F) :
    volume.real (cubeK (k : ℝ) ∩ F) = ∑ z ∈ boxK (N := N) k, volume.real (unitCell z ∩ F) := by
  have hfin : ∀ z, volume (unitCell z ∩ F) ≠ ⊤ := fun z =>
    measure_ne_top_of_subset inter_subset_left
      (by rw [unitCell, image_add_right, measure_preimage_add_right]
          exact (isBounded_cube _ _).measure_lt_top.ne)
  have h1 : volume (cubeK (k : ℝ) ∩ F) = volume (⋃ z ∈ boxK (N := N) k, unitCell z ∩ F) := by
    refine le_antisymm ?_ (measure_mono (iUnion₂_subset fun z hz =>
      inter_subset_inter_left _ (unitCell_subset hz)))
    calc volume (cubeK (k : ℝ) ∩ F)
        ≤ volume ((⋃ z ∈ boxK (N := N) k, unitCell z ∩ F) ∪ {x : Sp N | ∃ i, ∃ j : ℤ, x i = j}) := by
          refine measure_mono fun x hx => ?_
          by_cases h : x ∈ ⋃ z ∈ boxK (N := N) k, unitCell z
          · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 h
            exact Or.inl (mem_iUnion₂.2 ⟨z, hz, hxz, hx.2⟩)
          · exact Or.inr (cubeK_diff_subset k ⟨hx.1, h⟩)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [volume_grid_null, add_zero])
  rw [measureReal_def, h1, measure_biUnion_finset (fun z _ z' _ hzz' =>
    (unitCell_disjoint hzz').mono inter_subset_left inter_subset_left)
    (fun z _ => (isOpen_unitCell z).measurableSet.inter hF),
    ENNReal.toReal_sum (fun z _ => hfin z)]
  rfl

/-- Covariance of `𝒮_E` (Lemma 3.12): `𝒮_E(z + A)(ω) = 𝒮_E(A)(T_z ω)`. -/
theorem SE_translate (S : DynSystem P N) (H : Ω → Set (Sp N)) (A : Set (Sp N))
    (z : Fin N → ℤ) (ω : Ω) :
    SE S H ((fun x => x + zcast z) '' A) ω = SE S H A (S.T z ω) := by
  simp only [SE]
  rw [E_stationary S.toZAction H ω z]
  have h1 : (fun x => x + zcast z) ⁻¹' ((fun x => x + zcast z) '' A ∩ E S.toZAction H ω) =
      A ∩ (fun x => x + zcast z) ⁻¹' E S.toZAction H ω := by
    rw [preimage_inter, preimage_image_eq _ (add_left_injective _)]
  rw [← h1, measureReal_def, measureReal_def, measure_preimage_add_right]

/-- `𝒮_E(]0,k[ᴺ) = ∑_{z ∈ {0,…,k-1}ᴺ} 𝒮_E(]0,1[ᴺ) ∘ T_z`. -/
theorem SE_cubeK (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)}) (k : ℕ) :
    SE S H (cubeK (k : ℝ)) = ∑ z ∈ boxK (N := N) k, SE S H (cubeK 1) ∘ S.T z := by
  funext ω
  have hEm : MeasurableSet (E S.toZAction H ω) :=
    measurable_prodMk_left (measurableSet_graph_E S hH1)
  rw [Finset.sum_apply]
  simp only [Function.comp_apply, ← SE_translate]
  exact volume_cubeK_inter k hEm

/-- `𝔼^𝓘(𝒮_E(]0,k[ᴺ)) = kᴺ 𝔼^𝓘(𝒮_E(]0,1[ᴺ))`, from `𝔼^𝓘(X ∘ T_z) = 𝔼^𝓘(X)`. -/
theorem condExp_SE_cubeK [IsProbabilityMeasure P] (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)}) (k : ℕ) :
    P[SE S H (cubeK (k : ℝ)) | S.invSigma] =ᵐ[P]
      fun ω => (k : ℝ) ^ N * (P[SE S H (cubeK 1) | S.invSigma]) ω := by
  have hX : Integrable (SE S H (cubeK 1)) P :=
    (isSubadditiveProcess_SE S hH1).integrable _ (isOpen_cube _ _) (isBounded_cube _ _)
  have hint : ∀ z ∈ boxK (N := N) k, Integrable (SE S H (cubeK 1) ∘ S.T z) P := fun z _ =>
    ((S.preserving z).integrable_comp_emb (S.equivT z).measurableEmbedding).2 hX
  rw [SE_cubeK S hH1 k]
  refine (condExp_finsetSum hint _).trans ?_
  have hall : ∀ᵐ ω ∂P, ∀ z ∈ boxK (N := N) k,
      (P[SE S H (cubeK 1) ∘ S.T z | S.invSigma]) ω = (P[SE S H (cubeK 1) | S.invSigma]) ω :=
    (Finset.eventually_all _).2 fun z _ => S.condExp_comp_T hX z
  filter_upwards [hall] with ω hω
  rw [Finset.sum_apply, Finset.sum_congr rfl hω, Finset.sum_const, card_boxK, nsmul_eq_mul]
  push_cast; ring

/-! ### The density `ϱ = 𝔼^𝓘[𝓛ᴺ(]0,1[ᴺ ∩ E)]` -/

theorem zcast_zero' : zcast (0 : Fin N → ℤ) = 0 := by ext i; simp [zcast_apply]

theorem volume_cubeK_one : volume (cubeK (N := N) 1) = 1 := by
  rw [cubeK, volume_cube]; simp

theorem SE_le_one (S : DynSystem P N) (H : Ω → Set (Sp N)) (ω : Ω) :
    SE S H (cubeK 1) ω ≤ 1 := by
  have h := measureReal_mono (μ := volume) (inter_subset_left (s := cubeK (N := N) 1)
    (t := E S.toZAction H ω)) (by rw [volume_cubeK_one]; exact ENNReal.one_ne_top)
  rwa [measureReal_def (s := cubeK 1), volume_cubeK_one, ENNReal.toReal_one] at h

/-- Under (a) of Remark 3.9, `]0,1[ᴺ ∩ E(ω) = ]0,1[ᴺ ∖ cl H(ω)`. -/
theorem cubeK_inter_E (S : DynSystem P N) (H : Ω → Set (Sp N)) {ω : Ω}
    (ha : ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1) :
    cubeK 1 ∩ E S.toZAction H ω = cubeK 1 \ closure (H ω) := by
  ext x
  simp only [mem_inter_iff, mem_diff, mem_E]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := h 0
    rwa [S.T_zero, zcast_zero', sub_zero] at this
  · rintro ⟨hx, hxH⟩
    refine ⟨hx, fun z hz => ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; rw [S.T_zero, zcast_zero', sub_zero] at hz; exact hxH hz
    · apply hz0
      funext i
      have h1 := hx i (mem_univ i)
      have h2 := ha z hz i (mem_univ i)
      simp only [mem_Ioo, Pi.sub_apply, zcast_apply] at h1 h2
      have a1 : z i < 1 := by exact_mod_cast (show (z i : ℝ) < 1 by linarith [h1.2, h2.1])
      have a2 : -1 < z i := by exact_mod_cast (show (-1 : ℝ) < z i by linarith [h1.1, h2.2])
      simp only [Pi.zero_apply]; omega

/-- Under (a), `𝒮_E(]0,1[ᴺ)(ω) > 0`. -/
theorem SE_pos [NeZero N] (S : DynSystem P N) (H : Ω → Set (Sp N)) {ω : Ω}
    (ha : ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1) : 0 < SE S H (cubeK 1) ω := by
  have hH0 : closure (H ω) ⊆ cubeK 1 := by have := ha 0; rwa [S.T_zero] at this
  have hne : (cubeK (N := N) 1 \ closure (H ω)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have heq : cubeK (N := N) 1 = closure (H ω) := le_antisymm h hH0
    have hclopen : IsClopen (cubeK (N := N) 1) :=
      ⟨by rw [heq]; exact isClosed_closure, isOpen_cube _ _⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · have : (fun _ => (1 / 2 : ℝ)) ∈ cubeK (N := N) 1 := fun i _ => by
        simp only [mem_Ioo]; constructor <;> norm_num
      rw [h0] at this; exact this
    · have : (0 : Sp N) ∈ cubeK (N := N) 1 := by rw [h1]; exact mem_univ _
      have := this ⟨0, NeZero.pos N⟩ (mem_univ _)
      simp at this
  have hpos : 0 < volume (cubeK (N := N) 1 \ closure (H ω)) :=
    ((isOpen_cube _ _).sdiff isClosed_closure).measure_pos volume hne
  unfold SE
  rw [cubeK_inter_E S H ha, measureReal_def]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top_of_subset sdiff_subset
    (by rw [volume_cubeK_one]; exact ENNReal.one_ne_top))

/-- `0 < ϱ ≤ 1` a.e., where `ϱ = 𝔼^𝓘[𝒮_E(]0,1[ᴺ)]`. -/
theorem condExp_SE_mem [NeZero N] [IsProbabilityMeasure P] (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (ha : ∀ᵐ ω ∂P, ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1) :
    ∀ᵐ ω ∂P, 0 < (P[SE S H (cubeK 1) | S.invSigma]) ω ∧
      (P[SE S H (cubeK 1) | S.invSigma]) ω ≤ 1 := by
  set X := SE S H (cubeK 1)
  have hX : Integrable X P :=
    (isSubadditiveProcess_SE S hH1).integrable _ (isOpen_cube _ _) (isBounded_cube _ _)
  have hX0 : 0 ≤ᵐ[P] X := Eventually.of_forall fun ω => measureReal_nonneg
  have hle1 : P[X | S.invSigma] ≤ᵐ[P] fun _ => 1 := by
    have h := condExp_mono (m := S.invSigma) hX (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω => SE_le_one S H ω)
    rwa [condExp_const S.invSigma_le] at h
  have hXpos : ∀ᵐ ω ∂P, 0 < X ω := ha.mono fun ω hω => SE_pos S H hω
  -- `ϱ > 0` a.e.
  set A := {ω | (P[X | S.invSigma]) ω ≤ 0}
  have hAm : MeasurableSet[S.invSigma] A :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hint : ∫ ω in A, X ω ∂P = ∫ ω in A, (P[X | S.invSigma]) ω ∂P :=
    (setIntegral_condExp S.invSigma_le hX hAm).symm
  have hle0 : ∫ ω in A, (P[X | S.invSigma]) ω ∂P ≤ 0 :=
    setIntegral_nonpos (S.invSigma_le _ hAm) fun ω hω => hω
  have hge0 : 0 ≤ ∫ ω in A, X ω ∂P := setIntegral_nonneg_ae (S.invSigma_le _ hAm)
    (hX0.mono fun ω h _ => h)
  have hzero : ∫ ω in A, X ω ∂P = 0 := le_antisymm (hint ▸ hle0) hge0
  have hXA : X =ᵐ[P.restrict A] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hX0) hX.integrableOn).1 hzero
  have hPA : P A = 0 := by
    have h1 : ∀ᵐ ω ∂(P.restrict A), False := by
      filter_upwards [hXA, ae_restrict_of_ae hXpos] with ω h1 h2
      rw [h1] at h2; exact lt_irrefl _ h2
    rw [← Measure.restrict_apply_univ]
    exact ae_iff.1 h1 |> fun h => by simpa using h
  have hpos : ∀ᵐ ω ∂P, 0 < (P[X | S.invSigma]) ω := by
    rw [ae_iff]
    convert hPA using 2
    ext ω; simp [A]
  filter_upwards [hpos, hle1] with ω h1 h2 using ⟨h1, h2⟩

/-- Under (a) and (c) of Remark 3.9, `ϱ = 1 - 𝔼^𝓘[𝓛ᴺ(H(·))]` a.e. -/
theorem condExp_SE_eq [IsProbabilityMeasure P] (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (ha : ∀ᵐ ω ∂P, ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1)
    (hc : ∀ᵐ ω ∂P, volume (frontier (H ω)) = 0) :
    P[SE S H (cubeK 1) | S.invSigma] =ᵐ[P]
      fun ω => 1 - (P[fun ω => volume.real (H ω) | S.invSigma]) ω := by
  set X := SE S H (cubeK 1)
  have hX : Integrable X P :=
    (isSubadditiveProcess_SE S hH1).integrable _ (isOpen_cube _ _) (isBounded_cube _ _)
  have hXV : (fun ω => volume.real (H ω)) =ᵐ[P] fun ω => 1 - X ω := by
    filter_upwards [ha, hc] with ω hωa hωc
    have hH0 : closure (H ω) ⊆ cubeK 1 := by have := hωa 0; rwa [S.T_zero] at this
    have hcl : volume (closure (H ω)) = volume (H ω) := by
      refine le_antisymm ?_ (measure_mono subset_closure)
      calc volume (closure (H ω)) ≤ volume (H ω ∪ frontier (H ω)) :=
            measure_mono fun y hy => by
              by_cases h : y ∈ H ω
              · exact Or.inl h
              · exact Or.inr ⟨hy, fun hi => h (interior_subset hi)⟩
        _ ≤ volume (H ω) + volume (frontier (H ω)) := measure_union_le _ _
        _ = volume (H ω) := by rw [hωc, add_zero]
    have hXω : X ω = 1 - volume.real (closure (H ω)) := by
      simp only [X, SE]
      rw [cubeK_inter_E S H hωa, measureReal_sdiff hH0 isClosed_closure.measurableSet
        (by rw [volume_cubeK_one]; exact ENNReal.one_ne_top),
        measureReal_def (s := cubeK 1), volume_cubeK_one, ENNReal.toReal_one]
    rw [hXω, measureReal_def, measureReal_def, hcl]; ring
  have hVint : Integrable (fun ω => volume.real (H ω)) P :=
    ((integrable_const 1).sub hX).congr hXV.symm
  calc P[X | S.invSigma] =ᵐ[P] P[fun ω => 1 - (1 - X ω) | S.invSigma] := by
        refine condExp_congr_ae (Eventually.of_forall fun ω => ?_); ring
    _ =ᵐ[P] P[fun ω => 1 - volume.real (H ω) | S.invSigma] :=
        condExp_congr_ae (hXV.mono fun ω h => by
          have h' : volume.real (H ω) = 1 - X ω := h
          simp only; rw [h'])
    _ =ᵐ[P] P[fun _ => (1 : ℝ) | S.invSigma] - P[fun ω => volume.real (H ω) | S.invSigma] :=
        condExp_sub (integrable_const 1) hVint _
    _ =ᵐ[P] fun ω => 1 - (P[fun ω => volume.real (H ω) | S.invSigma]) ω := by
        rw [condExp_const S.invSigma_le]; rfl

/-! ### Conclusion: condition (C₁) -/

theorem measurableSet_Oeps (O : Set (Sp N)) (hOo : IsOpen O) (A : ZAction Ω N)
    (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) : MeasurableSet (Oeps O A H ω ε) := by
  refine hOo.measurableSet.diff (MeasurableSet.biUnion (to_countable _) fun z _ => ?_)
  exact (isClosed_closure.preimage ((continuous_const_smul _).sub continuous_const)).measurableSet

/-- Scaling: `𝓛ᴺ(Q_r(x) ∩ εE)/𝓛ᴺ(Q_r(x)) = 𝒮_E(ε⁻¹Q_r(x))/𝓛ᴺ(ε⁻¹Q_r(x))`. -/
theorem ratio_scaledE (S : DynSystem P N) (H : Ω → Set (Sp N)) (ω : Ω) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) (x : Sp N) :
    volume.real (cube r x ∩ scaledE S.toZAction H ω ε) / volume.real (cube r x) =
      SE S H (cube (r / ε) (ε⁻¹ • x)) ω / volume.real (cube (r / ε) (ε⁻¹ • x)) := by
  have hpre : ∀ T : Set (Sp N), (fun y : Sp N => ε⁻¹ • y) ⁻¹' (cube (r / ε) (ε⁻¹ • x) ∩ T) =
      cube r x ∩ (fun y : Sp N => ε⁻¹ • y) ⁻¹' T := by
    intro T
    rw [preimage_inter]
    congr 1
    ext y
    simp only [mem_preimage, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Pi.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : ε⁻¹ * x i - r / ε / 2 = ε⁻¹ * (x i - r / 2) := by field_simp
        rw [this] at h1
        exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hε)).1 h1
      · have : ε⁻¹ * x i + r / ε / 2 = ε⁻¹ * (x i + r / 2) := by field_simp
        rw [this] at h2
        exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hε)).1 h2
    · rintro ⟨h1, h2⟩
      constructor
      · have : ε⁻¹ * x i - r / ε / 2 = ε⁻¹ * (x i - r / 2) := by field_simp
        rw [this]; exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hε)).2 h1
      · have : ε⁻¹ * x i + r / ε / 2 = ε⁻¹ * (x i + r / 2) := by field_simp
        rw [this]; exact (mul_lt_mul_iff_of_pos_left (inv_pos.2 hε)).2 h2
  have hscale : ∀ T : Set (Sp N), volume (cube r x ∩ (fun y : Sp N => ε⁻¹ • y) ⁻¹' T) =
      ENNReal.ofReal |((ε⁻¹) ^ N)⁻¹| * volume (cube (r / ε) (ε⁻¹ • x) ∩ T) := by
    intro T
    rw [← hpre, Measure.addHaar_preimage_smul volume (inv_ne_zero hε.ne'), Module.finrank_fin_fun]
  have hE : scaledE S.toZAction H ω ε = (fun y : Sp N => ε⁻¹ • y) ⁻¹' E S.toZAction H ω := rfl
  have h1 := hscale (E S.toZAction H ω)
  have h2 := hscale univ
  rw [preimage_univ, inter_univ, inter_univ] at h2
  rw [hE, measureReal_def, measureReal_def, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [SE]
  rw [mul_div_mul_left _ _ (by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    exact abs_pos.2 (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hε.ne'))) |>.ne'), measureReal_def,
    measureReal_def]

/-- **Lemma 3.15** (`Lemma-Random-Grid`), **condition (C₁)**: under (H₁) and (a) of Remark 3.9,
for `ℙ`-a.e. `ω`, `𝟙_{O_ε(ω)} ⇀* ϱ(ω)` in `L^∞(O)` with `ϱ(ω) = 𝔼^𝓘[𝒮_E(]0,1[ᴺ)](ω) ∈ ]0,1]`
(`= 1 - 𝔼^𝓘[𝓛ᴺ(H(·))](ω)` under (c), `condExp_SE_eq`). -/
theorem lemma314_C1 [NeZero N] (hAK : CitedSubadditiveErgodic.{u} N) [IsProbabilityMeasure P]
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (ha : ∀ᵐ ω ∂P, ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) :
    ∀ᵐ ω ∂P, HasDensity O (Oeps O S.toZAction H ω) ((P[SE S H (cubeK 1) | S.invSigma]) ω) := by
  set ϱ := P[SE S H (cubeK 1) | S.invSigma]
  have hAKω := hAK P S (SE S H) (isSubadditiveProcess_SE S hH1)
  have hk : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (P[SE S H (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω = ((k : ℝ) + 1) ^ N * ϱ ω := by
    refine ae_all_iff.2 fun k => ?_
    have := condExp_SE_cubeK S hH1 (k + 1)
    push_cast at this
    exact this
  filter_upwards [hAKω, hk, condExp_SE_mem S hH1 ha] with ω hω hkω hρ
  have hinf : (⨅ k : ℕ, (P[SE S H (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω / ((k : ℝ) + 1) ^ N) =
      ϱ ω := by
    have : ∀ k : ℕ, (P[SE S H (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω / ((k : ℝ) + 1) ^ N = ϱ ω := by
      intro k; rw [hkω k]; field_simp
    simp_rw [this, ciInf_const]
  refine hasDensity_of_cubes hOo hOb (measurableSet_Oeps O hOo _ H ω) (fun ε => sdiff_subset)
    hρ.1 hρ.2 fun r x hr hQO => ?_
  set Q := cube r x
  have hQpos : 0 < volume.real Q := by
    rw [measureReal_def, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    exact pow_pos hr N
  -- `𝓛ᴺ(Q ∩ εE) → ϱ 𝓛ᴺ(Q)`
  have hratio : Tendsto (fun ε => volume.real (Q ∩ scaledE S.toZAction H ω ε) / volume.real Q)
      (𝓝[>] 0) (𝓝 (ϱ ω)) := by
    rw [← hinf]
    refine (hω r x hr).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ratio_scaledE S H ω hε r x).symm
  have hE : Tendsto (fun ε => volume.real (Q ∩ scaledE S.toZAction H ω ε)) (𝓝[>] 0)
      (𝓝 (ϱ ω * volume.real Q)) := by
    refine (hratio.mul_const (volume.real Q)).congr fun ε => ?_
    exact div_mul_cancel₀ _ hQpos.ne'
  -- comparison with `O_ε` (Lemma 3.11)
  have hB : Tendsto (fun ε => volume.real (Blayer O ε)) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_volume_Blayer hOo hOb)
    rw [ENNReal.toReal_zero] at this
    exact this
  have hQt : ∀ T : Set (Sp N), T ⊆ O → volume T ≠ ⊤ := fun T hT =>
    ((measure_mono hT).trans_lt hOb.measure_lt_top).ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE (by simpa using hE.add hB) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine measureReal_mono (fun y hy => ⟨?_, hy.1⟩) (hQt _ (inter_subset_left.trans
      (sdiff_subset (s := O) (t := ⋃ z ∈ Zeps O ε, hole S.toZAction H ω ε z))))
    exact inter_scaledE_subset_Oeps O S.toZAction H ω ε ⟨hQO hy.1, hy.2⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (measureReal_mono (s₁ := Oeps O S.toZAction H ω ε ∩ Q)
      (s₂ := (Q ∩ scaledE S.toZAction H ω ε) ∪ Blayer O ε) (fun y hy => ?_)
      (measure_union_lt_top (lt_top_iff_ne_top.2 (hQt _ (inter_subset_left.trans hQO)))
        (lt_top_iff_ne_top.2 (hQt _ fun y hy => hy.1))).ne).trans (measureReal_union_le _ _)
    by_cases hyE : y ∈ scaledE S.toZAction H ω ε
    · exact Or.inl ⟨hy.2, hyE⟩
    · exact Or.inr (Oeps_diff_scaledE_subset hOo S.toZAction H hHY ω hε ⟨hy.1, hyE⟩)

end StochHomog
