import StochHomog.ErgodicZN
import Homogenization.Subadditive

/-!
# The subadditive ergodic theorem (Theorem `AK-Subadd-Theorem`)

Proof of `CitedSubadditiveErgodic` for processes with `0 ≤ 𝒮(A) ≤ C|A|` (Definition
`Def-Subadditive-Process`, uniform version, see `IsSubadditiveProcess`), following
Akcoglu–Krengel:

* **Tiling** (`SubaddAt.tile`): `𝒮(R) ≤ k⁻ᴺ ∑_{z∈Z} 𝒮(z + ]0,k[ᴺ) + C(|R| - #Z)` for every finite
  family `Z` of cells `z + ]0,k[ᴺ ⊆ R` (one subadditivity per residue class of `z` mod `k`, then
  averaging over the `kᴺ` classes). With the ergodic theorem on boxes (`ErgodicZN.lean`) this gives
  the upper bound `limsup ≤ 𝔼^𝓘 𝒮(]0,k[ᴺ)/kᴺ` for every `k`.
* **Maximal inequality**: for `G = k⁻ᴺ∑ 𝒮(cells) - 𝒮` on integer cubes, a Vitali selection in
  `ℤᴺ` and the expectation give `ℙ(sup_{n ≥ m₀} G((-n,n)ᴺ)/(2n)ᴺ > λ) ≤ 2·3ᴺ δₖ/λ`, with
  `δₖ = 𝔼𝒮(]0,k[ᴺ)/kᴺ - inf_m 𝔼𝒮(]0,m[ᴺ)/mᴺ`; hence the lower bound on centred integer cubes.
* **Arbitrary cubes** `ε⁻¹Q`: tiling of the complement of `ε⁻¹Q` in a large centred integer cube.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace StochHomog

open Homogenization

variable {N : ℕ}

/-! ### A subadditive bounded set function (one `ω`) -/

/-- Subadditivity and boundedness of a real set function on bounded open sets. -/
structure SubaddAt (𝒮 : Set (Sp N) → ℝ) (C : ℝ) : Prop where
  sub : ∀ A B C' : Set (Sp N), IsOpen A → Bornology.IsBounded A → IsOpen B → IsOpen C' →
    B ⊆ A → C' ⊆ A → Disjoint B C' → volume (A \ (B ∪ C')) = 0 → 𝒮 A ≤ 𝒮 B + 𝒮 C'
  bnd : ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A → 0 ≤ 𝒮 A ∧ 𝒮 A ≤ C * volume.real A

namespace SubaddAt

variable {𝒮 : Set (Sp N) → ℝ} {C : ℝ}

theorem empty (h : SubaddAt 𝒮 C) : 𝒮 ∅ = 0 :=
  le_antisymm (by simpa using (h.bnd ∅ isOpen_empty Bornology.isBounded_empty).2)
    (h.bnd ∅ isOpen_empty Bornology.isBounded_empty).1

/-- Finite subadditivity (adapted from `Homogenization.SubaddCube.le_sum`). -/
theorem le_sum (h : SubaddAt 𝒮 C) {ι : Type*} (s : Finset ι) {A : Set (Sp N)}
    (hAo : IsOpen A) (hAb : Bornology.IsBounded A) {B : ι → Set (Sp N)}
    (hBo : ∀ i, IsOpen (B i)) (hBA : ∀ i ∈ s, B i ⊆ A)
    (hBd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hcov : volume (A \ ⋃ i ∈ s, B i) = 0) : 𝒮 A ≤ ∑ i ∈ s, 𝒮 (B i) := by
  classical
  have key : ∀ t ⊆ s, 𝒮 (⋃ i ∈ t, B i) ≤ ∑ i ∈ t, 𝒮 (B i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [h.empty]
    | @insert a t ha ih =>
      intro hts
      have hts' : t ⊆ s := (Finset.subset_insert a t).trans hts
      have has : a ∈ s := hts (Finset.mem_insert_self a t)
      have hU : (⋃ i ∈ insert a t, B i) = B a ∪ ⋃ i ∈ t, B i := Finset.set_biUnion_insert a t B
      rw [Finset.sum_insert ha]
      have hUo : IsOpen (⋃ i ∈ t, B i) := isOpen_biUnion fun i _ => hBo i
      have hsubA : (⋃ i ∈ insert a t, B i) ⊆ A := iUnion₂_subset fun i hi => hBA i (hts hi)
      calc 𝒮 (⋃ i ∈ insert a t, B i) ≤ 𝒮 (B a) + 𝒮 (⋃ i ∈ t, B i) := by
            refine h.sub _ _ _ (isOpen_biUnion fun i _ => hBo i) (hAb.subset hsubA) (hBo a) hUo
              ?_ ?_ ?_ ?_
            · rw [hU]; exact subset_union_left
            · rw [hU]; exact subset_union_right
            · rw [Set.disjoint_iUnion₂_right]
              intro i hi
              exact hBd a has i (hts' hi) fun h => ha (h ▸ hi)
            · rw [hU, sdiff_self, measure_empty]
        _ ≤ 𝒮 (B a) + ∑ i ∈ t, 𝒮 (B i) := add_le_add le_rfl (ih hts')
  have hUo : IsOpen (⋃ i ∈ s, B i) := isOpen_biUnion fun i _ => hBo i
  calc 𝒮 A ≤ 𝒮 (⋃ i ∈ s, B i) + 𝒮 ∅ :=
        h.sub _ _ _ hAo hAb hUo isOpen_empty (iUnion₂_subset hBA) (empty_subset _)
          (Set.disjoint_empty _) (by rwa [union_empty])
    _ ≤ _ := by rw [h.empty, add_zero]; exact key s subset_rfl

end SubaddAt

/-! ### Cells `z + ]0,k[ᴺ` -/

/-- The cell `z + ]0,k[ᴺ`. -/
def kcell (k : ℕ) (z : Fin N → ℤ) : Set (Sp N) := cube (k : ℝ) (fun i => (z i : ℝ) + k / 2)

theorem mem_kcell {k : ℕ} {z : Fin N → ℤ} {x : Sp N} :
    x ∈ kcell k z ↔ ∀ i, (z i : ℝ) < x i ∧ x i < z i + k := by
  simp only [kcell, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem kcell_eq_image (k : ℕ) (z : Fin N → ℤ) :
    kcell k z = (fun x => x + zcast z) '' cubeK (k : ℝ) := by
  ext x
  rw [mem_kcell]
  constructor
  · intro h
    refine ⟨x - zcast z, ?_, by simp⟩
    simp only [cubeK, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Pi.sub_apply,
      zcast_apply]
    intro i; constructor <;> linarith [(h i).1, (h i).2]
  · rintro ⟨y, hy, rfl⟩ i
    simp only [cubeK, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hy
    simp only [Pi.add_apply, zcast_apply]
    constructor <;> linarith [(hy i).1, (hy i).2]

theorem isOpen_kcell (k : ℕ) (z : Fin N → ℤ) : IsOpen (kcell k z) := isOpen_cube _ _

theorem isBounded_kcell (k : ℕ) (z : Fin N → ℤ) : Bornology.IsBounded (kcell k z) :=
  isBounded_cube _ _

theorem volume_kcell (k : ℕ) (z : Fin N → ℤ) : volume.real (kcell k z) = (k : ℝ) ^ N := by
  rw [measureReal_def, kcell, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

theorem kcell_nonempty {k : ℕ} (hk : 0 < k) (z : Fin N → ℤ) : (kcell k z).Nonempty := by
  refine ⟨fun i => (z i : ℝ) + k / 2, mem_kcell.2 fun i => ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  constructor <;> linarith

theorem kcell_disjoint_of_emod {k : ℕ} (hk : 0 < k) {z z' : Fin N → ℤ} (hne : z ≠ z')
    (hmod : ∀ i, z i % k = z' i % k) : Disjoint (kcell k z) (kcell k z') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h1 := (mem_kcell.1 hx i)
  have h2 := (mem_kcell.1 hx' i)
  have hdvd : (k : ℤ) ∣ z i - z' i := Int.ModEq.dvd (show z' i ≡ z i [ZMOD k] from (hmod i).symm)
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have hck : (k : ℤ) ≤ |z i - z' i| := by
    rw [hc, abs_mul, abs_of_pos (by exact_mod_cast hk : (0 : ℤ) < k)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hc0)
  have hck' : (k : ℝ) ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hck
  rcases le_abs'.1 hck' with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem volume_diff_closure_biUnion_kcell (k : ℕ) (Z : Finset (Fin N → ℤ)) {A : Set (Sp N)} :
    volume (A \ ((⋃ z ∈ Z, kcell k z) ∪ (A \ closure (⋃ z ∈ Z, kcell k z)))) = 0 := by
  refine SubaddCube.frontier_null_of_finset Z (fun _ => (k : ℝ)) (fun z i => (z i : ℝ) + k / 2)
    ?_ ?_
  · rintro x ⟨hxA, hx⟩
    by_contra h
    exact hx (Or.inr ⟨hxA, h⟩)
  · exact Set.disjoint_left.2 fun x hx hxB => hx.2 (Or.inl hxB)

/-! ### Tiling -/

namespace SubaddAt

variable {𝒮 : Set (Sp N) → ℝ} {C : ℝ}

/-- One residue class: `𝒮(R) ≤ ∑_{z∈Z} 𝒮(cell z) + C(|R| - kᴺ #Z)` for pairwise disjoint cells. -/
theorem tile_disjoint (h : SubaddAt 𝒮 C) (hC : 0 ≤ C) {k : ℕ} {R : Set (Sp N)} (hRo : IsOpen R)
    (hRb : Bornology.IsBounded R) (Z : Finset (Fin N → ℤ)) (hZ : ∀ z ∈ Z, kcell k z ⊆ R)
    (hd : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (kcell k z) (kcell k z')) :
    𝒮 R ≤ ∑ z ∈ Z, 𝒮 (kcell k z) + C * (volume.real R - (k : ℝ) ^ N * Z.card) := by
  set B := ⋃ z ∈ Z, kcell k z
  have hBo : IsOpen B := isOpen_biUnion fun z _ => isOpen_kcell k z
  have hBR : B ⊆ R := iUnion₂_subset hZ
  set rest := R \ closure B
  have hresto : IsOpen rest := hRo.sdiff isClosed_closure
  have h1 : 𝒮 R ≤ 𝒮 B + 𝒮 rest :=
    h.sub R B rest hRo hRb hBo hresto hBR diff_subset
      (Set.disjoint_left.2 fun x hxB hxr => hxr.2 (subset_closure hxB))
      (volume_diff_closure_biUnion_kcell k Z)
  have h2 : 𝒮 B ≤ ∑ z ∈ Z, 𝒮 (kcell k z) :=
    h.le_sum Z hBo (hRb.subset hBR) (fun z => isOpen_kcell k z)
      (fun z hz => subset_biUnion_of_mem (u := fun z => kcell k z) hz) hd (by simp [B])
  have hvolB : volume.real B = (k : ℝ) ^ N * Z.card := by
    rw [measureReal_biUnion_finset (fun z hz z' hz' hne => hd z hz z' hz' hne)
      (fun z _ => (isOpen_kcell k z).measurableSet)
      (fun z _ => (isBounded_kcell k z).measure_lt_top.ne)]
    simp [volume_kcell, mul_comm]
  have h3 : 𝒮 rest ≤ C * (volume.real R - (k : ℝ) ^ N * Z.card) := by
    refine (h.bnd rest hresto (hRb.subset diff_subset)).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← hvolB, ← measureReal_diff hBR hBo.measurableSet hRb.measure_lt_top.ne]
    exact measureReal_mono (diff_subset_diff_right subset_closure)
      (measure_ne_top_of_subset diff_subset hRb.measure_lt_top.ne)
  linarith

/-- **Tiling**: `kᴺ 𝒮(R) ≤ ∑_{z∈Z} 𝒮(cell z) + C(kᴺ|R| - kᴺ #Z)` for every finite family of
cells `z + ]0,k[ᴺ ⊆ R` (averaging over the residue classes mod `k`). -/
theorem tile (h : SubaddAt 𝒮 C) (hC : 0 ≤ C) {k : ℕ} (hk : 0 < k) {R : Set (Sp N)}
    (hRo : IsOpen R) (hRb : Bornology.IsBounded R) (Z : Finset (Fin N → ℤ))
    (hZ : ∀ z ∈ Z, kcell k z ⊆ R) :
    (k : ℝ) ^ N * 𝒮 R ≤ ∑ z ∈ Z, 𝒮 (kcell k z) +
      C * ((k : ℝ) ^ N * volume.real R - (k : ℝ) ^ N * Z.card) := by
  classical
  set Y : Finset (Fin N → ℤ) := boxZ 0 (fun _ => (k : ℤ))
  set g : (Fin N → ℤ) → (Fin N → ℤ) := fun z i => z i % k
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hgY : ∀ z ∈ Z, g z ∈ Y := fun z _ => mem_boxZ.2 fun i =>
    ⟨by simpa using Int.emod_nonneg (z i) hk',
      by simpa using Int.emod_lt_of_pos (z i) (by exact_mod_cast hk : (0 : ℤ) < k)⟩
  have hcardY : (Y.card : ℝ) = (k : ℝ) ^ N := by
    rw [card_boxZ (fun i => by simp), volZ]; simp
  have hphase : ∀ y ∈ Y, 𝒮 R ≤ ∑ z ∈ Z with g z = y, 𝒮 (kcell k z) +
      C * (volume.real R - (k : ℝ) ^ N * (Z.filter fun z => g z = y).card) := by
    intro y _
    refine h.tile_disjoint hC hRo hRb _ (fun z hz => hZ z (Finset.mem_filter.1 hz).1) ?_
    intro z hz z' hz' hne
    refine kcell_disjoint_of_emod hk hne fun i => ?_
    have e1 := (Finset.mem_filter.1 hz).2
    have e2 := (Finset.mem_filter.1 hz').2
    have := congrFun (e1.trans e2.symm) i
    exact this
  have hsum := Finset.sum_le_sum hphase
  rw [Finset.sum_const, nsmul_eq_mul, hcardY, Finset.sum_add_distrib,
    Finset.sum_fiberwise_of_maps_to hgY, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hcardY, ← Finset.mul_sum] at hsum
  have hc : (∑ y ∈ Y, ((Z.filter fun z => g z = y).card : ℝ)) = Z.card := by
    rw [Finset.card_eq_sum_card_fiberwise hgY]; push_cast; rfl
  rw [hc] at hsum
  linarith

end SubaddAt

/-! ### Cells in a cube -/

/-- Lower corner of the box of cells `z + ]0,k[ᴺ` contained in `cube L w`. -/
noncomputable def inLo (L : ℝ) (w : Sp N) : Fin N → ℤ := fun i => ⌈w i - L / 2⌉

/-- Upper corner (excluded) of the box of cells contained in `cube L w`. -/
noncomputable def inHi (k : ℕ) (L : ℝ) (w : Sp N) : Fin N → ℤ :=
  fun i => max (inLo L w i) (⌊w i + L / 2⌋ - k + 1)

/-- Lower corner of a box containing all cells meeting `closure (cube L w)`. -/
noncomputable def outLo (k : ℕ) (L : ℝ) (w : Sp N) : Fin N → ℤ := fun i => ⌊w i - L / 2⌋ - k

/-- Upper corner of a box containing all cells meeting `closure (cube L w)`. -/
noncomputable def outHi (L : ℝ) (w : Sp N) : Fin N → ℤ := fun i => ⌈w i + L / 2⌉ + 1

theorem inLo_le_inHi (k : ℕ) (L : ℝ) (w : Sp N) (i : Fin N) : inLo L w i ≤ inHi k L w i :=
  le_max_left _ _

theorem mem_cube_iff {L : ℝ} {w x : Sp N} :
    x ∈ cube L w ↔ ∀ i, w i - L / 2 < x i ∧ x i < w i + L / 2 := by
  simp [cube, Set.mem_pi]

theorem kcell_subset_cube {k : ℕ} {L : ℝ} {w : Sp N} {z : Fin N → ℤ}
    (hz : z ∈ boxZ (inLo L w) (inHi k L w)) : kcell k z ⊆ cube L w := by
  intro x hx
  rw [mem_kcell] at hx
  rw [mem_boxZ] at hz
  rw [mem_cube_iff]
  intro i
  obtain ⟨h1, h2⟩ := hz i
  have hlo : w i - L / 2 ≤ z i := by
    have := Int.le_ceil (w i - L / 2)
    have h1' : (⌈w i - L / 2⌉ : ℝ) ≤ z i := by exact_mod_cast h1
    linarith
  have hhi : (z i : ℝ) + k ≤ w i + L / 2 := by
    have h2' : z i < max (inLo L w i) (⌊w i + L / 2⌋ - k + 1) := h2
    have h3 : z i < ⌊w i + L / 2⌋ - k + 1 := by
      rcases lt_max_iff.1 h2' with h | h
      · exact absurd h1 (not_le.2 h)
      · exact h
    have h4 : z i + k ≤ ⌊w i + L / 2⌋ := by omega
    have h5 : ((z i + k : ℤ) : ℝ) ≤ w i + L / 2 :=
      (Int.cast_le.2 h4).trans (Int.floor_le _)
    push_cast at h5; exact h5
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem kcell_disjoint_closure_cube {k : ℕ} {L : ℝ} {w : Sp N} {z : Fin N → ℤ}
    (hz : z ∉ boxZ (outLo k L w) (outHi L w)) : Disjoint (kcell k z) (closure (cube L w)) := by
  rw [mem_boxZ] at hz
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  refine Set.disjoint_left.2 fun x hx hxc => ?_
  have hcl := cube_subset_pi_Icc L w
  have hxI : x ∈ Set.pi univ fun i => Icc (w i - L / 2) (w i + L / 2) :=
    closure_minimal hcl (isClosed_set_pi fun _ _ => isClosed_Icc) hxc
  have hxi := hxI i (mem_univ i)
  have hxk := (mem_kcell.1 hx) i
  by_cases h : outLo k L w i ≤ z i
  · have h' := hi h
    have : (⌈w i + L / 2⌉ : ℝ) + 1 ≤ z i := by exact_mod_cast h'
    linarith [Int.le_ceil (w i + L / 2), hxi.2, hxk.1]
  · push Not at h
    have : (z i : ℝ) + k < ⌊w i - L / 2⌋ := by
      have : z i + k < ⌊w i - L / 2⌋ := by simp only [outLo] at h; omega
      exact_mod_cast this
    linarith [Int.floor_le (w i - L / 2), hxi.1, hxk.2]

theorem sub_inLo_inHi {k : ℕ} {L : ℝ} {w : Sp N} (i : Fin N) :
    L - k - 1 ≤ ((inHi k L w i - inLo L w i : ℤ) : ℝ) := by
  have h1 : ((⌊w i + L / 2⌋ - k + 1 - ⌈w i - L / 2⌉ : ℤ) : ℝ) ≤ ((inHi k L w i - inLo L w i : ℤ) : ℝ) := by
    exact_mod_cast (by simp only [inHi, inLo]; omega)
  push_cast at h1 ⊢
  linarith [Int.lt_floor_add_one (w i + L / 2), Int.ceil_lt_add_one (w i - L / 2)]

theorem sub_inLo_inHi_le {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 ≤ L) {w : Sp N} (i : Fin N) :
    ((inHi k L w i - inLo L w i : ℤ) : ℝ) ≤ L := by
  simp only [inHi, inLo]
  rcases le_total (⌈w i - L / 2⌉) (⌊w i + L / 2⌋ - k + 1) with h | h
  · rw [max_eq_right h]
    push_cast
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Int.floor_le (w i + L / 2), Int.le_ceil (w i - L / 2)]
  · rw [max_eq_left h]; simp; exact hL

theorem sub_outLo_outHi_le {k : ℕ} {L : ℝ} {w : Sp N} (i : Fin N) :
    ((outHi L w i - outLo k L w i : ℤ) : ℝ) ≤ L + k + 3 := by
  simp only [outHi, outLo]
  push_cast
  linarith [Int.ceil_lt_add_one (w i + L / 2), Int.lt_floor_add_one (w i - L / 2)]

theorem volZ_in_ge {k : ℕ} {L : ℝ} (hL : (k : ℝ) + 1 ≤ L) (w : Sp N) :
    (L - k - 1) ^ N ≤ volZ (inLo L w) (inHi k L w) := by
  rw [volZ, ← Fin.prod_const N]
  exact Finset.prod_le_prod (fun _ _ => by linarith) fun i _ => sub_inLo_inHi i

theorem volZ_in_le {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 ≤ L) (w : Sp N) :
    volZ (inLo L w) (inHi k L w) ≤ L ^ N := by
  rw [volZ, ← Fin.prod_const N]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => sub_inLo_inHi_le hk hL i
  have := inLo_le_inHi k L w i
  have h : (0 : ℝ) ≤ ((inHi k L w i - inLo L w i : ℤ) : ℝ) := by exact_mod_cast (by omega)
  exact h

theorem volZ_out_le {k : ℕ} {L : ℝ} (hL : 0 ≤ L) (w : Sp N) :
    volZ (outLo k L w) (outHi L w) ≤ (L + k + 3) ^ N := by
  rw [volZ, ← Fin.prod_const N]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => sub_outLo_outHi_le i
  have : outLo k L w i ≤ outHi L w i := by
    simp only [outLo, outHi]
    have h1 := Int.floor_le (w i - L / 2)
    have h2 := Int.le_ceil (w i + L / 2)
    have : (⌊w i - L / 2⌋ : ℝ) ≤ ⌈w i + L / 2⌉ := by linarith
    have : ⌊w i - L / 2⌋ ≤ ⌈w i + L / 2⌉ := by exact_mod_cast this
    omega
  have h : (0 : ℝ) ≤ ((outHi L w i - outLo k L w i : ℤ) : ℝ) := by exact_mod_cast (by omega)
  exact h

theorem volume_real_cube {L : ℝ} (hL : 0 ≤ L) (w : Sp N) : volume.real (cube L w) = L ^ N := by
  rw [measureReal_def, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-! ### The deterministic estimates on cubes -/

namespace SubaddAt

variable {𝒮 : Set (Sp N) → ℝ} {C : ℝ}

/-- **Upper estimate**: `kᴺ 𝒮(Q_L(w)) ≤ ∑_{cells ⊆ Q_L(w)} 𝒮(cell) + C kᴺ (Lᴺ - #cells)`. -/
theorem upper_est (h : SubaddAt 𝒮 C) (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 ≤ L)
    (w : Sp N) :
    (k : ℝ) ^ N * 𝒮 (cube L w) ≤ ∑ z ∈ boxZ (inLo L w) (inHi k L w), 𝒮 (kcell k z) +
      C * ((k : ℝ) ^ N * L ^ N - (k : ℝ) ^ N * volZ (inLo L w) (inHi k L w)) := by
  have := h.tile hC hk (isOpen_cube L w) (isBounded_cube L w) (boxZ (inLo L w) (inHi k L w))
    fun z hz => kcell_subset_cube hz
  rwa [card_boxZ (inLo_le_inHi k L w), volume_real_cube hL] at this

theorem boxIn_subset_boxIn {k : ℕ} {L L' : ℝ} {w w' : Sp N}
    (hcont : ∀ i, w' i - L' / 2 ≤ w i - L / 2 ∧ w i + L / 2 ≤ w' i + L' / 2) :
    boxZ (inLo L w) (inHi k L w) ⊆ boxZ (inLo L' w') (inHi k L' w') := by
  intro z hz
  rw [mem_boxZ] at hz ⊢
  intro i
  obtain ⟨h1, h2⟩ := hz i
  have hlo : inLo L' w' i ≤ inLo L w i := Int.ceil_mono (hcont i).1
  have hfl : ⌊w i + L / 2⌋ ≤ ⌊w' i + L' / 2⌋ := Int.floor_mono (hcont i).2
  refine ⟨hlo.trans h1, ?_⟩
  have h3 : z i < ⌊w i + L / 2⌋ - k + 1 := by
    rcases lt_max_iff.1 h2 with h | h
    · exact absurd h1 (not_le.2 h)
    · exact h
  exact lt_of_lt_of_le (by omega : z i < ⌊w' i + L' / 2⌋ - k + 1) (le_max_right _ _)

theorem boxIn_subset_boxOut {k : ℕ} {L : ℝ} {w : Sp N} :
    boxZ (inLo L w) (inHi k L w) ⊆ boxZ (outLo k L w) (outHi L w) := by
  intro z hz
  rw [mem_boxZ] at hz ⊢
  intro i
  obtain ⟨h1, h2⟩ := hz i
  have hfc : ⌊w i - L / 2⌋ ≤ ⌈w i - L / 2⌉ := Int.floor_le_ceil _
  have hfc' : ⌊w i + L / 2⌋ ≤ ⌈w i + L / 2⌉ := Int.floor_le_ceil _
  constructor
  · simp only [outLo, inLo] at h1 ⊢; omega
  · have h3 : z i < ⌊w i + L / 2⌋ - k + 1 := by
      rcases lt_max_iff.1 h2 with h | h
      · exact absurd h1 (not_le.2 h)
      · exact h
    simp only [outHi]; omega

/-- **Lower estimate**: for `Q_L(w) ⊆ Q_{L'}(w')`, by tiling `Q_{L'}(w') ∖ cl Q_L(w)`. -/
theorem lower_est (h : SubaddAt 𝒮 C) (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) {L L' : ℝ}
    (hL : 0 ≤ L) (hL' : 0 ≤ L') {w w' : Sp N}
    (hcont : ∀ i, w' i - L' / 2 ≤ w i - L / 2 ∧ w i + L / 2 ≤ w' i + L' / 2)
    (hnn : ∀ z, 0 ≤ 𝒮 (kcell k z)) :
    (k : ℝ) ^ N * 𝒮 (cube L' w') ≤ (k : ℝ) ^ N * 𝒮 (cube L w) +
      (∑ z ∈ boxZ (inLo L' w') (inHi k L' w'), 𝒮 (kcell k z) -
        ∑ z ∈ boxZ (inLo L w) (inHi k L w), 𝒮 (kcell k z)) +
      C * ((k : ℝ) ^ N * (L' ^ N - L ^ N) -
        (k : ℝ) ^ N * (volZ (inLo L' w') (inHi k L' w') - volZ (outLo k L w) (outHi L w))) := by
  classical
  set A := cube L w
  set Bg := cube L' w'
  have hAB : A ⊆ Bg := fun x hx => by
    rw [mem_cube_iff] at hx ⊢
    intro i; constructor <;> linarith [(hx i).1, (hx i).2, (hcont i).1, (hcont i).2]
  set R := Bg \ closure A
  have hRo : IsOpen R := (isOpen_cube _ _).sdiff isClosed_closure
  have h1 : 𝒮 Bg ≤ 𝒮 A + 𝒮 R := by
    refine h.sub Bg A R (isOpen_cube _ _) (isBounded_cube _ _) (isOpen_cube _ _) hRo hAB
      diff_subset (Set.disjoint_left.2 fun x hxA hxR => hxR.2 (subset_closure hxA)) ?_
    refine measure_mono_null (t := frontier A) ?_ (volume_frontier_cube L w)
    rintro x ⟨hxB, hx⟩
    rw [(isOpen_cube L w).frontier_eq]
    refine ⟨?_, fun hxA => hx (Or.inl hxA)⟩
    by_contra hc
    exact hx (Or.inr ⟨hxB, hc⟩)
  set Zb := boxZ (inLo L' w') (inHi k L' w')
  set Za := boxZ (inLo L w) (inHi k L w)
  set Zo := boxZ (outLo k L w) (outHi L w)
  set ZR := Zb \ Zo
  have hZR : ∀ z ∈ ZR, kcell k z ⊆ R := by
    intro z hz
    obtain ⟨hzb, hzo⟩ := Finset.mem_sdiff.1 hz
    intro x hx
    exact ⟨kcell_subset_cube hzb hx, fun hxc =>
      Set.disjoint_left.1 (kcell_disjoint_closure_cube hzo) hx hxc⟩
  have h2 := h.tile hC hk hRo ((isBounded_cube L' w').subset diff_subset) ZR hZR
  have hvolR : volume.real R ≤ L' ^ N - L ^ N := by
    rw [← volume_real_cube hL' w', ← volume_real_cube hL w,
      ← measureReal_diff hAB (isOpen_cube L w).measurableSet (isBounded_cube L' w').measure_lt_top.ne]
    exact measureReal_mono (diff_subset_diff_right subset_closure)
      (measure_ne_top_of_subset diff_subset (isBounded_cube L' w').measure_lt_top.ne)
  have hcard : volZ (inLo L' w') (inHi k L' w') - volZ (outLo k L w) (outHi L w) ≤
      (ZR.card : ℝ) := by
    rw [← card_boxZ (inLo_le_inHi k L' w'), ← card_boxZ (p := outLo k L w) (q := outHi L w) ?_]
    · have := Finset.le_card_sdiff Zo Zb
      have h' : (Zb.card : ℝ) - Zo.card ≤ (Zb \ Zo).card := by
        have : Zb.card ≤ (Zb \ Zo).card + Zo.card := by
          have := Finset.card_le_card_sdiff_add_card (s := Zb) (t := Zo); omega
        have : (Zb.card : ℝ) ≤ (Zb \ Zo).card + Zo.card := by exact_mod_cast this
        linarith
      exact h'
    · intro i
      simp only [outLo, outHi]
      have h1 := Int.floor_le (w i - L / 2)
      have h2 := Int.le_ceil (w i + L / 2)
      have : (⌊w i - L / 2⌋ : ℝ) ≤ ⌈w i + L / 2⌉ := by linarith
      have : ⌊w i - L / 2⌋ ≤ ⌈w i + L / 2⌉ := by exact_mod_cast this
      omega
  have hsum : ∑ z ∈ ZR, 𝒮 (kcell k z) + ∑ z ∈ Za, 𝒮 (kcell k z) ≤ ∑ z ∈ Zb, 𝒮 (kcell k z) := by
    have hdisj : Disjoint ZR Za := Finset.disjoint_left.2 fun z hz hza =>
      (Finset.mem_sdiff.1 hz).2 (boxIn_subset_boxOut hza)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset Finset.sdiff_subset
      (boxIn_subset_boxIn hcont)) fun z _ _ => hnn z
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ N := by positivity
  have h3 : C * ((k : ℝ) ^ N * volume.real R - (k : ℝ) ^ N * ZR.card) ≤
      C * ((k : ℝ) ^ N * (L' ^ N - L ^ N) -
        (k : ℝ) ^ N * (volZ (inLo L' w') (inHi k L' w') - volZ (outLo k L w) (outHi L w))) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    have := mul_le_mul_of_nonneg_left hvolR hk0
    have := mul_le_mul_of_nonneg_left hcard hk0
    linarith
  nlinarith

end SubaddAt

/-! ### The covering argument of the maximal inequality (one `ω`) -/

namespace SubaddAt

variable {𝒮 : Set (Sp N) → ℝ} {C : ℝ}

/-- The excess `∑ 𝒮(cells) - kᴺ 𝒮` on the cube `c + (-n,n)ᴺ`. -/
noncomputable def gexc (𝒮 : Set (Sp N) → ℝ) (k n : ℕ) (c : Fin N → ℤ) : ℝ :=
  ∑ z ∈ boxZ (inLo (2 * n) (zcast c)) (inHi k (2 * n) (zcast c)), 𝒮 (kcell k z) -
    (k : ℝ) ^ N * 𝒮 (cube (2 * n) (zcast c))

theorem mem_boxZ_of_cube_inter {c b : Fin N → ℤ} {n m : ℕ}
    (hne : (cube (2 * (n : ℝ)) (zcast c) ∩ cube (2 * (m : ℝ)) (zcast b)).Nonempty)
    (hnm : (n : ℝ) ≤ 2 * m) :
    c ∈ boxZ (fun i => b i - 3 * m + 1) (fun i => b i + 3 * m) := by
  obtain ⟨x, hx1, hx2⟩ := hne
  rw [mem_cube_iff] at hx1 hx2
  rw [mem_boxZ]
  intro i
  have a1 := hx1 i
  have a2 := hx2 i
  simp only [zcast_apply] at a1 a2
  have h1 : ((b i : ℤ) : ℝ) - 3 * m < c i := by linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : ((c i : ℤ) : ℝ) < b i + 3 * m := by linarith [a1.1, a1.2, a2.1, a2.2]
  have h1' : b i - 3 * (m : ℤ) < c i := by exact_mod_cast h1
  have h2' : c i < b i + 3 * (m : ℤ) := by exact_mod_cast h2
  constructor <;> omega

theorem cube_subset_big {c : Fin N → ℤ} {n R₀ M nB : ℕ} (hc : c ∈ boxZ (fun _ => -(R₀ : ℤ)) (fun _ => R₀))
    (hn : n ≤ M) (hB : R₀ + M ≤ nB) (i : Fin N) :
    (0 : Sp N) i - 2 * (nB : ℝ) / 2 ≤ zcast c i - 2 * (n : ℝ) / 2 ∧
      zcast c i + 2 * (n : ℝ) / 2 ≤ (0 : Sp N) i + 2 * (nB : ℝ) / 2 := by
  rw [mem_boxZ] at hc
  have h1 : (-(R₀ : ℤ) : ℝ) ≤ c i := by exact_mod_cast (hc i).1
  have h2 : ((c i : ℤ) : ℝ) < R₀ := by exact_mod_cast (hc i).2
  have h3 : (n : ℝ) ≤ M := by exact_mod_cast hn
  have h4 : (R₀ : ℝ) + M ≤ nB := by exact_mod_cast hB
  simp only [Pi.zero_apply, zcast_apply]
  push_cast at h1
  constructor <;> linarith

/-- **The covering argument** (one `ω`): if `J ⊆ [-R₀,R₀)ᴺ` is a finite set of centres `c`
with radii `n_c ∈ [m₀, M]` whose excess is `> λ kᴺ (2n_c)ᴺ`, then
`λ/2 · kᴺ #J ≤ 3ᴺ (excess on (-n_B,n_B)ᴺ + C kᴺ (|(-n_B,n_B)ᴺ| - #cells))` (Vitali selection). -/
theorem maximal_count (h : SubaddAt 𝒮 C) (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) {m₀ M R₀ nB : ℕ} (hm₀1 : 1 ≤ m₀)
    (hm₀ : ∀ n : ℕ, m₀ ≤ n → C * ((2 * (n : ℝ) + k + 3) ^ N - (2 * (n : ℝ)) ^ N) ≤
      lam / 2 * (2 * (n : ℝ)) ^ N)
    (hB : R₀ + M ≤ nB) (hnn : ∀ z, 0 ≤ 𝒮 (kcell k z)) (J : Finset (Fin N → ℤ))
    (hJ : J ⊆ boxZ (fun _ => -(R₀ : ℤ)) (fun _ => R₀)) (n : (Fin N → ℤ) → ℕ)
    (hn : ∀ c ∈ J, m₀ ≤ n c ∧ n c ≤ M)
    (hG : ∀ c ∈ J, lam * (k : ℝ) ^ N * (2 * (n c : ℝ)) ^ N < gexc 𝒮 k (n c) c) :
    lam / 2 * (k : ℝ) ^ N * J.card ≤ 3 ^ N * (gexc 𝒮 k nB 0 + C * (k : ℝ) ^ N *
      ((2 * (nB : ℝ)) ^ N - volZ (inLo (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
        (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ))))) := by
  classical
  set A : (Fin N → ℤ) → Set (Sp N) := fun c => cube (2 * (n c : ℝ)) (zcast c)
  have hAne : ∀ c ∈ (J : Set (Fin N → ℤ)), (A c).Nonempty := fun c hc => by
    refine ⟨zcast c, mem_cube_iff.2 fun i => ?_⟩
    have : (1 : ℝ) ≤ n c := by exact_mod_cast hm₀1.trans (hn c hc).1
    constructor <;> linarith
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement A
    (J : Set (Fin N → ℤ)) (fun c => (n c : ℝ)) 2 one_lt_two (fun _ _ => Nat.cast_nonneg _) M
    (fun c hc => by exact_mod_cast (hn c hc).2) hAne
  set uF := J.filter (· ∈ u)
  have huF : ∀ b ∈ uF, b ∈ J ∧ b ∈ u := fun b hb => Finset.mem_filter.1 hb
  have hdisj : ∀ b ∈ uF, ∀ b' ∈ uF, b ≠ b' → Disjoint (A b) (A b') := fun b hb b' hb' hne =>
    hud (huF b hb).2 (huF b' hb').2 hne
  -- counting
  have hcount : (J.card : ℝ) ≤ 3 ^ N * ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N := by
    have hsub : J ⊆ uF.biUnion fun b => boxZ (fun i => b i - 3 * n b + 1) (fun i => b i + 3 * n b) := by
      intro c hc
      obtain ⟨b, hbu, hne, hle⟩ := hcov c hc
      exact Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hut hbu, hbu⟩,
        mem_boxZ_of_cube_inter hne hle⟩
    have h1 : (J.card : ℝ) ≤ ∑ b ∈ uF,
        ((boxZ (fun i => b i - 3 * n b + 1) (fun i => b i + 3 * n b)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb1 : 1 ≤ n b := hm₀1.trans (hn b (huF b hb).1).1
    rw [card_boxZ (fun i => by omega), volZ]
    have e : ∀ i, (((b i + 3 * n b) - (b i - 3 * n b + 1) : ℤ) : ℝ) = 6 * n b - 1 := fun i => by
      push_cast; ring
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow]
    have : (1 : ℝ) ≤ n b := by exact_mod_cast hb1
    exact pow_le_pow_left₀ (by linarith) (by linarith) N
  -- the big cube
  set Bg := cube (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ))
  have hcontB : ∀ b ∈ J, ∀ i, zcast (0 : Fin N → ℤ) i - 2 * (nB : ℝ) / 2 ≤
      zcast b i - 2 * (n b : ℝ) / 2 ∧ zcast b i + 2 * (n b : ℝ) / 2 ≤
        zcast (0 : Fin N → ℤ) i + 2 * (nB : ℝ) / 2 := fun b hb i => by
    have := cube_subset_big (hJ hb) (hn b hb).2 hB i
    simpa using this
  have hAB : ∀ b ∈ J, A b ⊆ Bg := fun b hb x hx => by
    rw [mem_cube_iff] at hx ⊢
    intro i; constructor <;> linarith [(hx i).1, (hx i).2, (hcontB b hb i).1, (hcontB b hb i).2]
  set U := ⋃ b ∈ uF, A b
  have hUo : IsOpen U := isOpen_biUnion fun b _ => isOpen_cube _ _
  have hUB : U ⊆ Bg := iUnion₂_subset fun b hb => hAB b (huF b hb).1
  set rest := Bg \ closure U
  have hresto : IsOpen rest := (isOpen_cube _ _).sdiff isClosed_closure
  have hBb : Bornology.IsBounded Bg := isBounded_cube _ _
  have s1 : 𝒮 Bg ≤ 𝒮 U + 𝒮 rest := by
    refine h.sub Bg U rest (isOpen_cube _ _) hBb hUo hresto hUB diff_subset
      (Set.disjoint_left.2 fun x hxU hxr => hxr.2 (subset_closure hxU)) ?_
    refine SubaddCube.frontier_null_of_finset uF (fun b => 2 * (n b : ℝ)) (fun b => zcast b) ?_ ?_
    · rintro x ⟨hxB, hx⟩
      by_contra hc
      exact hx (Or.inr ⟨hxB, hc⟩)
    · exact Set.disjoint_left.2 fun x hx hxU => hx.2 (Or.inl hxU)
  have s2 : 𝒮 U ≤ ∑ b ∈ uF, 𝒮 (A b) :=
    h.le_sum uF hUo (hBb.subset hUB) (fun b => isOpen_cube _ _)
      (fun b hb => subset_biUnion_of_mem (u := A) hb) hdisj (by simp [U])
  set boxB := boxZ (inLo (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
    (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
  set bIn : (Fin N → ℤ) → Finset (Fin N → ℤ) := fun b =>
    boxZ (inLo (2 * (n b : ℝ)) (zcast b)) (inHi k (2 * (n b : ℝ)) (zcast b))
  set bOut : (Fin N → ℤ) → Finset (Fin N → ℤ) := fun b =>
    boxZ (outLo k (2 * (n b : ℝ)) (zcast b)) (outHi (2 * (n b : ℝ)) (zcast b))
  set ZR := boxB \ uF.biUnion bOut
  have hZR : ∀ z ∈ ZR, kcell k z ⊆ rest := by
    intro z hz
    obtain ⟨hzb, hzo⟩ := Finset.mem_sdiff.1 hz
    intro x hx
    refine ⟨kcell_subset_cube hzb hx, fun hxc => ?_⟩
    rw [Finset.closure_biUnion] at hxc
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxc
    exact Set.disjoint_left.1 (kcell_disjoint_closure_cube (fun h' => hzo
      (Finset.mem_biUnion.2 ⟨b, hb, h'⟩))) hx hxb
  have s3 := h.tile hC hk hresto (hBb.subset diff_subset) ZR hZR
  have hvolU : volume.real U = ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N := by
    rw [measureReal_biUnion_finset (fun b hb b' hb' hne => hdisj b hb b' hb' hne)
      (fun b _ => (isOpen_cube _ _).measurableSet)
      (fun b _ => (isBounded_cube _ _).measure_lt_top.ne)]
    refine Finset.sum_congr rfl fun b _ => volume_real_cube (by positivity) _
  have hvolR : volume.real rest ≤ (2 * (nB : ℝ)) ^ N - ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N := by
    rw [← hvolU, ← volume_real_cube (by positivity : (0 : ℝ) ≤ 2 * nB) (zcast (0 : Fin N → ℤ)),
      ← measureReal_diff hUB hUo.measurableSet hBb.measure_lt_top.ne]
    exact measureReal_mono (diff_subset_diff_right subset_closure)
      (measure_ne_top_of_subset diff_subset hBb.measure_lt_top.ne)
  have hcardR : volZ (inLo (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
      (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ))) -
        ∑ b ∈ uF, (2 * (n b : ℝ) + k + 3) ^ N ≤ (ZR.card : ℝ) := by
    rw [← card_boxZ (inLo_le_inHi k _ _)]
    have h1 : (boxB.card : ℝ) ≤ ZR.card + (uF.biUnion bOut).card := by
      have := Finset.card_le_card_sdiff_add_card (s := boxB) (t := uF.biUnion bOut)
      exact_mod_cast this
    have h2 : ((uF.biUnion bOut).card : ℝ) ≤ ∑ b ∈ uF, (2 * (n b : ℝ) + k + 3) ^ N := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      push_cast
      refine Finset.sum_le_sum fun b _ => ?_
      rw [card_boxZ]
      · exact volZ_out_le (by positivity) _
      · intro i
        simp only [outLo, outHi]
        have h1 := Int.floor_le (zcast b i - 2 * (n b : ℝ) / 2)
        have h2 := Int.le_ceil (zcast b i + 2 * (n b : ℝ) / 2)
        have : (⌊zcast b i - 2 * (n b : ℝ) / 2⌋ : ℝ) ≤ ⌈zcast b i + 2 * (n b : ℝ) / 2⌉ := by
          have : (0 : ℝ) ≤ n b := Nat.cast_nonneg _
          linarith
        have : ⌊zcast b i - 2 * (n b : ℝ) / 2⌋ ≤ ⌈zcast b i + 2 * (n b : ℝ) / 2⌉ := by
          exact_mod_cast this
        omega
    linarith
  have hpd : ∀ b ∈ uF, ∀ b' ∈ uF, b ≠ b' → Disjoint (bIn b) (bIn b') := by
    intro b hb b' hb' hne
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨x, hx⟩ := kcell_nonempty (by omega : 0 < k) z
    exact Set.disjoint_left.1 (hdisj b hb b' hb' hne) (kcell_subset_cube hz hx)
      (kcell_subset_cube hz' hx)
  have hsum : ∑ z ∈ ZR, 𝒮 (kcell k z) + ∑ b ∈ uF, ∑ z ∈ bIn b, 𝒮 (kcell k z) ≤
      ∑ z ∈ boxB, 𝒮 (kcell k z) := by
    have hd2 : Disjoint ZR (uF.biUnion bIn) := Finset.disjoint_left.2 fun z hz hz' => by
      obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz'
      exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_biUnion.2 ⟨b, hb, boxIn_subset_boxOut hzb⟩)
    rw [← Finset.sum_biUnion hpd, ← Finset.sum_union hd2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset Finset.sdiff_subset ?_)
      fun z _ _ => hnn z
    intro z hz
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.1 hz
    exact boxIn_subset_boxIn (hcontB b (huF b hb).1) hzb
  have hGb : ∀ b ∈ uF, lam * (k : ℝ) ^ N * (2 * (n b : ℝ)) ^ N <
      ∑ z ∈ bIn b, 𝒮 (kcell k z) - (k : ℝ) ^ N * 𝒮 (A b) := fun b hb =>
    hG b (huF b hb).1
  have hm : ∀ b ∈ uF, C * ((2 * (n b : ℝ) + k + 3) ^ N - (2 * (n b : ℝ)) ^ N) ≤
      lam / 2 * (2 * (n b : ℝ)) ^ N := fun b hb => hm₀ (n b) (hn b (huF b hb).1).1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ N := by positivity
  -- combine
  have key : lam / 2 * (k : ℝ) ^ N * ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N ≤
      gexc 𝒮 k nB 0 + C * (k : ℝ) ^ N * ((2 * (nB : ℝ)) ^ N - volZ (inLo (2 * (nB : ℝ))
        (zcast (0 : Fin N → ℤ))) (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))) := by
    have e1 : gexc 𝒮 k nB 0 = ∑ z ∈ boxB, 𝒮 (kcell k z) - (k : ℝ) ^ N * 𝒮 Bg := by
      simp only [gexc, boxB, Bg]
    have hsG := Finset.sum_le_sum fun b hb => (hGb b hb).le
    have hsm := Finset.sum_le_sum hm
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsm
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsG
    have hC3 : C * ((k : ℝ) ^ N * volume.real rest - (k : ℝ) ^ N * ZR.card) ≤
        C * ((k : ℝ) ^ N * ((2 * (nB : ℝ)) ^ N - ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N) -
          (k : ℝ) ^ N * (volZ (inLo (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
            (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ))) -
              ∑ b ∈ uF, (2 * (n b : ℝ) + k + 3) ^ N)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      have := mul_le_mul_of_nonneg_left hvolR hk0
      have := mul_le_mul_of_nonneg_left hcardR hk0
      linarith
    have hsplit : ∑ b ∈ uF, (2 * (n b : ℝ) + k + 3) ^ N =
        ∑ b ∈ uF, ((2 * (n b : ℝ) + k + 3) ^ N - (2 * (n b : ℝ)) ^ N) +
          ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit] at hC3
    have hkC := mul_le_mul_of_nonneg_left hsm hk0
    rw [e1]
    nlinarith [s1, s2, s3, hsum, hsG, hC3, hkC]
  calc lam / 2 * (k : ℝ) ^ N * J.card ≤ lam / 2 * (k : ℝ) ^ N *
        (3 ^ N * ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 3 ^ N * (lam / 2 * (k : ℝ) ^ N * ∑ b ∈ uF, (2 * (n b : ℝ)) ^ N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

end SubaddAt

theorem inLo_zcast (n : ℕ) (c : Fin N → ℤ) :
    inLo (2 * (n : ℝ)) (zcast c) = fun i => c i - n := by
  funext i
  simp only [inLo, zcast_apply]
  rw [show (c i : ℝ) - 2 * (n : ℝ) / 2 = ((c i - n : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]

theorem inHi_zcast (k n : ℕ) (c : Fin N → ℤ) :
    inHi k (2 * (n : ℝ)) (zcast c) = fun i => max (c i - n) (c i + n - k + 1) := by
  funext i
  simp only [inHi, inLo_zcast]
  simp only [zcast_apply]
  rw [show (c i : ℝ) + 2 * (n : ℝ) / 2 = ((c i + n : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]

/-! ### Asymptotics on cubes (one `ω`) -/

theorem tendsto_ratio_pow (a : ℝ) :
    Tendsto (fun L : ℝ => ((L + a) / L) ^ N) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => 1 + a * L⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul a).const_add 1
  have h2 := h.pow N
  rw [one_pow] at h2
  refine h2.congr' (eventually_atTop.2 ⟨1, fun L hL => ?_⟩)
  have : L ≠ 0 := by linarith
  congr 1; field_simp

/-- The box of cells of a cube `Q_L(w)` with `|wᵢ| ≤ LX` lies in `[-D, D]ᴺ`, `D = ⌈L(X+1)⌉`. -/
theorem boxIn_bounds {k : ℕ} {L X : ℝ} (hL : 2 ≤ L) (hX : 0 ≤ X) {w : Sp N}
    (hw : ∀ i, |w i| ≤ L * X) (i : Fin N) :
    -(⌈L * (X + 1)⌉₊ : ℤ) ≤ inLo L w i ∧ inHi k L w i ≤ ⌈L * (X + 1)⌉₊ := by
  have hD : L * (X + 1) ≤ (⌈L * (X + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hLX : L * (X + 1) = L * X + L := by ring
  have hwi := abs_le.1 (hw i)
  constructor
  · have h1 : -(⌈L * (X + 1)⌉₊ : ℝ) ≤ inLo L w i := by
      simp only [inLo]
      have := Int.le_ceil (w i - L / 2)
      nlinarith
    exact_mod_cast h1
  · simp only [inHi]
    refine max_le ?_ ?_
    · have h1 : ((inLo L w i : ℤ) : ℝ) ≤ (⌈L * (X + 1)⌉₊ : ℝ) := by
        simp only [inLo]
        have := Int.ceil_lt_add_one (w i - L / 2)
        nlinarith
      exact_mod_cast h1
    · have h1 : ((⌊w i + L / 2⌋ - k + 1 : ℤ) : ℝ) ≤ (⌈L * (X + 1)⌉₊ : ℝ) := by
        have := Int.floor_le (w i + L / 2)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        linarith
      exact_mod_cast h1

/-- **Upper asymptotics** (one `ω`): `𝒮(Q_L(w))/Lᴺ ≤ c/kᴺ + η` for `L` large, uniformly in
`|w| ≤ LX`, where `c` is the ergodic limit of the cell values. -/
theorem SubaddAt.upper_asymp {𝒮 : Set (Sp N) → ℝ} {C : ℝ} (h : SubaddAt 𝒮 C) (hC : 0 ≤ C)
    {k : ℕ} (hk : 1 ≤ k) {g : (Fin N → ℤ) → ℝ} (hcell : ∀ z, 𝒮 (kcell k z) = g z) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hMP : ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ, (∀ i, p i ≤ q i) →
      (∀ i, -(D : ℤ) ≤ p i ∧ q i ≤ D) → |∑ z ∈ boxZ p q, g z - volZ p q * c| ≤ η * D ^ N)
    {X : ℝ} (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in atTop, ∀ w : Sp N, (∀ i, |w i| ≤ L * X) → 𝒮 (cube L w) / L ^ N ≤ c / k ^ N + η := by
  have hk0 : (0 : ℝ) < (k : ℝ) ^ N := by positivity
  have hX2 : (0 : ℝ) < (X + 2) ^ N := by positivity
  set η' := η * (k : ℝ) ^ N / (3 * (X + 2) ^ N)
  have hη' : 0 < η' := by positivity
  obtain ⟨R, hR⟩ := hMP η' hη'
  have hV := ((tendsto_ratio_pow (N := N) (-(k : ℝ) - 1)).const_mul C)
  rw [mul_one] at hV
  have hV' : ∀ᶠ L in atTop, C - η / 3 < C * ((L + (-(k : ℝ) - 1)) / L) ^ N :=
    hV.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hV', eventually_ge_atTop (max (max (R : ℝ) ((k : ℝ) + 1)) 2)] with L hL1 hL2 w hw
  have hLR : (R : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL2)
  have hLk : (k : ℝ) + 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL2)
  have hL2' : (2 : ℝ) ≤ L := (le_max_right _ _).trans hL2
  have hL0 : (0 : ℝ) < L := by linarith
  have hLN : (0 : ℝ) < L ^ N := by positivity
  set D := ⌈L * (X + 1)⌉₊
  have hDL : L * (X + 1) ≤ (D : ℝ) := Nat.le_ceil _
  have hDu : (D : ℝ) ≤ L * (X + 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L * (X + 1) by positivity)
    nlinarith
  have hRD : R ≤ D := by
    have : (R : ℝ) ≤ D := by nlinarith
    exact_mod_cast this
  have hup := h.upper_est hC hk hL0.le w
  have hmp := hR D hRD (inLo L w) (inHi k L w) (inLo_le_inHi k L w)
    (boxIn_bounds hL2' hX hw)
  simp only [hcell] at hup
  set V := volZ (inLo L w) (inHi k L w)
  have hVle : V ≤ L ^ N := volZ_in_le hk hL0.le w
  have hVge : (L - k - 1) ^ N ≤ V := volZ_in_ge hLk w
  have hDN : (D : ℝ) ^ N ≤ L ^ N * (X + 2) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hDu N
  have hsum : ∑ z ∈ boxZ (inLo L w) (inHi k L w), g z ≤ V * c + η' * (L ^ N * (X + 2) ^ N) := by
    have := (abs_le.1 hmp).2
    have := mul_le_mul_of_nonneg_left hDN hη'.le
    linarith
  have hratio : (L - k - 1) ^ N = L ^ N * ((L + (-(k : ℝ) - 1)) / L) ^ N := by
    rw [div_pow, mul_div_cancel₀ _ hLN.ne']; ring_nf
  have hη'e : η' * (L ^ N * (X + 2) ^ N) = η / 3 * (k : ℝ) ^ N * L ^ N := by
    simp only [η']; field_simp
  rw [div_le_iff₀ hLN]
  have hgoal : (k : ℝ) ^ N * 𝒮 (cube L w) ≤ (k : ℝ) ^ N * ((c / (k : ℝ) ^ N + η) * L ^ N) := by
    have e1 : (k : ℝ) ^ N * ((c / (k : ℝ) ^ N + η) * L ^ N) = c * L ^ N + η * (k : ℝ) ^ N * L ^ N := by
      field_simp
    rw [e1]
    have h1 : V * c ≤ L ^ N * c := mul_le_mul_of_nonneg_right hVle hc0
    have h2 : C * ((k : ℝ) ^ N * L ^ N - (k : ℝ) ^ N * V) ≤
        C * ((k : ℝ) ^ N * L ^ N - (k : ℝ) ^ N * (L ^ N * ((L + (-(k : ℝ) - 1)) / L) ^ N)) := by
      rw [← hratio]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hC
    have h3 : C * ((k : ℝ) ^ N * L ^ N - (k : ℝ) ^ N * (L ^ N * ((L + (-(k : ℝ) - 1)) / L) ^ N)) ≤
        η / 3 * (k : ℝ) ^ N * L ^ N := by
      have : C * ((k : ℝ) ^ N * L ^ N - (k : ℝ) ^ N * (L ^ N * ((L + (-(k : ℝ) - 1)) / L) ^ N)) =
          (k : ℝ) ^ N * L ^ N * (C - C * ((L + (-(k : ℝ) - 1)) / L) ^ N) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left (show C - C * ((L + (-(k : ℝ) - 1)) / L) ^ N ≤ η / 3
        by linarith) (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ N * L ^ N)
      linarith
    have h4 : (0 : ℝ) ≤ η / 3 * (k : ℝ) ^ N * L ^ N := by positivity
    linarith
  exact le_of_mul_le_mul_left hgoal hk0

theorem tendsto_ratio_pow_nat (a : ℝ) :
    Tendsto (fun n : ℕ => ((2 * (n : ℝ) + a) / (2 * (n : ℝ))) ^ N) atTop (𝓝 1) :=
  (tendsto_ratio_pow a).comp ((tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)

theorem ratio_pow_le_one {L a : ℝ} (hL : 0 < L) (ha : a ≤ 0) (h : 0 ≤ L + a) :
    ((L + a) / L) ^ N ≤ 1 :=
  pow_le_one₀ (div_nonneg h hL.le) ((div_le_one hL).2 (by linarith))

/-- **Lower asymptotics** (one `ω`): with the lower bound `(K')` on the centred integer cubes,
`γ - (λ+δ)(2X+4)ᴺ - λ ≤ 𝒮(Q_L(w))/Lᴺ` for `L` large, uniformly in `|w| ≤ LX`, if `c/kᴺ ≤ γ+δ`. -/
theorem SubaddAt.lower_asymp {𝒮 : Set (Sp N) → ℝ} {C : ℝ} (h : SubaddAt 𝒮 C) (hC : 0 ≤ C)
    {k : ℕ} (hk : 1 ≤ k) {g : (Fin N → ℤ) → ℝ} (hcell : ∀ z, 𝒮 (kcell k z) = g z) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hMP : ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ, (∀ i, p i ≤ q i) →
      (∀ i, -(D : ℤ) ≤ p i ∧ q i ≤ D) → |∑ z ∈ boxZ p q, g z - volZ p q * c| ≤ η * D ^ N)
    {X : ℝ} (hX : 0 ≤ X) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγk : c / (k : ℝ) ^ N ≤ γ + δ)
    (hK : ∀ lam > 0, ∀ᶠ n : ℕ in atTop,
      (γ - lam) * (2 * (n : ℝ)) ^ N ≤ 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))))
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ L in atTop, ∀ w : Sp N, (∀ i, |w i| ≤ L * X) →
      γ - (lam + δ) * (2 * X + 4) ^ N - lam ≤ 𝒮 (cube L w) / L ^ N := by
  have hk0 : (0 : ℝ) < (k : ℝ) ^ N := by positivity
  set K := (k : ℝ) ^ N
  have hX2 : (0 : ℝ) < (X + 2) ^ N := by positivity
  set Amax := (2 * X + 4) ^ N
  have hAmax : 0 ≤ Amax := by positivity
  set η' := lam * K / (8 * (X + 2) ^ N)
  have hη' : 0 < η' := by positivity
  obtain ⟨R, hR⟩ := hMP η' hη'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hK lam hlam)
  have hV2 := ((tendsto_ratio_pow_nat (N := N) (-(k : ℝ) - 1)).const_mul (C * Amax))
  rw [mul_one] at hV2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hV2.eventually (lt_mem_nhds (show C * Amax - lam / 4 < C * Amax by linarith)))
  have hV1 := ((tendsto_ratio_pow (N := N) (-(k : ℝ) - 1)).const_mul γ)
  rw [mul_one] at hV1
  have hV3 := ((tendsto_ratio_pow (N := N) ((k : ℝ) + 3)).const_mul C)
  rw [mul_one] at hV3
  filter_upwards [hV1.eventually (lt_mem_nhds (show γ - lam / 4 < γ by linarith)),
    hV3.eventually (gt_mem_nhds (show C < C + lam / 4 by linarith)),
    eventually_ge_atTop (max (max (R : ℝ) ((k : ℝ) + 1)) (max 2 (max (n₀ : ℝ) n₁)))]
    with L hL1 hL3 hL2 w hw
  have hLR : (R : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL2)
  have hLk : (k : ℝ) + 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL2)
  have hL2' : (2 : ℝ) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL2)
  have hLn₀ : (n₀ : ℝ) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL2))
  have hLn₁ : (n₁ : ℝ) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL2))
  have hL0 : (0 : ℝ) < L := by linarith
  set PL := L ^ N
  have hPL : 0 < PL := by positivity
  set n := ⌈L * (X + 1)⌉₊
  have hnL : L * (X + 1) ≤ (n : ℝ) := Nat.le_ceil _
  have hnu : (n : ℝ) ≤ L * (X + 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L * (X + 1) by positivity)
    nlinarith
  have hLnn : L ≤ (n : ℝ) := by nlinarith
  have hRn : R ≤ n := by exact_mod_cast hLR.trans hLnn
  have hn₀n : n₀ ≤ n := by exact_mod_cast hLn₀.trans hLnn
  have hn₁n : n₁ ≤ n := by exact_mod_cast hLn₁.trans hLnn
  set P2 := (2 * (n : ℝ)) ^ N
  -- the ingredients
  have hcont : ∀ i, zcast (0 : Fin N → ℤ) i - 2 * (n : ℝ) / 2 ≤ w i - L / 2 ∧
      w i + L / 2 ≤ zcast (0 : Fin N → ℤ) i + 2 * (n : ℝ) / 2 := fun i => by
    have hwi := abs_le.1 (hw i)
    have : L * (X + 1) = L * X + L := by ring
    simp only [zcast_apply, Int.cast_zero, Pi.zero_apply]
    constructor <;> nlinarith
  have hnn : ∀ z, 0 ≤ 𝒮 (kcell k z) := fun z =>
    (h.bnd _ (isOpen_kcell k z) (isBounded_kcell k z)).1
  have hlow := h.lower_est hC hk hL0.le (by positivity) hcont hnn
  simp only [hcell] at hlow
  have hboxB : ∀ i, -(n : ℤ) ≤ inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) i ∧
      inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) i ≤ n := fun i => by
    rw [inLo_zcast, inHi_zcast]
    simp only [Pi.zero_apply, zero_sub, zero_add]
    exact ⟨le_refl _, max_le (by omega) (by omega)⟩
  have hmpB := hR n hRn _ _ (inLo_le_inHi k _ _) hboxB
  have hmpA := hR n hRn (inLo L w) (inHi k L w) (inLo_le_inHi k L w) (boxIn_bounds hL2' hX hw)
  have hSB := hn₀ n hn₀n
  set VB := volZ (inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
  set VA := volZ (inLo L w) (inHi k L w)
  set VO := volZ (outLo k L w) (outHi L w)
  have hVB1 : VB ≤ P2 := volZ_in_le hk (by positivity) _
  have hk2n : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hVB2 : (2 * (n : ℝ) - k - 1) ^ N ≤ VB := volZ_in_ge hk2n _
  have hVA : (L - k - 1) ^ N ≤ VA := volZ_in_ge hLk w
  have hVO : VO ≤ (L + k + 3) ^ N := volZ_out_le hL0.le w
  set q1 := ((L + (-(k : ℝ) - 1)) / L) ^ N
  set q2 := ((2 * (n : ℝ) + (-(k : ℝ) - 1)) / (2 * (n : ℝ))) ^ N
  set q3 := ((L + ((k : ℝ) + 3)) / L) ^ N
  have e1 : (L - k - 1) ^ N = PL * q1 := by
    simp only [q1, PL]; rw [div_pow, mul_div_cancel₀ _ (by positivity)]; ring_nf
  have hn0 : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have e2 : (2 * (n : ℝ) - k - 1) ^ N = P2 * q2 := by
    simp only [q2, P2]; rw [div_pow, mul_div_cancel₀ _ (by positivity)]; ring_nf
  have e3 : (L + k + 3) ^ N = PL * q3 := by
    simp only [q3, PL]; rw [div_pow, mul_div_cancel₀ _ (by positivity)]; ring_nf
  have hq1 : q1 ≤ 1 := ratio_pow_le_one hL0 (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    (by linarith)
  have hq2 : q2 ≤ 1 := ratio_pow_le_one hn0 (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    (by linarith)
  have hq10 : 0 ≤ q1 := pow_nonneg (div_nonneg (by linarith) hL0.le) N
  have hPLP2 : PL ≤ P2 := pow_le_pow_left₀ hL0.le (by linarith) N
  have hP2A : P2 ≤ Amax * PL := by
    simp only [P2, Amax, PL]; rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [hnu]) N
  have hnN : (n : ℝ) ^ N ≤ (X + 2) ^ N * PL := by
    simp only [PL]; rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hnu]) N
  have hη'e : η' * ((X + 2) ^ N * PL) = lam * K / 8 * PL := by
    simp only [η']; field_simp
  have hcK : c ≤ K * (γ + δ) := by
    rw [div_le_iff₀ hk0] at hγk; linarith only [hγk]
  have hB := (abs_le.1 hmpB).2
  have hA := (abs_le.1 hmpA).1
  -- the products
  have hPLq1 : PL * q1 ≤ PL := mul_le_of_le_one_right hPL.le hq1
  have p1 : (VB - VA) * c ≤ (P2 - PL * q1) * (K * (γ + δ)) := by
    have hsub : VB - VA ≤ P2 - PL * q1 := by linarith only [hVB1, hVA, e1]
    have hpos : 0 ≤ P2 - PL * q1 := by linarith only [hPLq1, hPLP2]
    calc (VB - VA) * c ≤ (P2 - PL * q1) * c := mul_le_mul_of_nonneg_right hsub hc0
      _ ≤ _ := mul_le_mul_of_nonneg_left hcK hpos
  have p2 : K * (γ * PL * (1 - q1)) ≤ K * (lam / 4 * PL) := by
    have h0 : γ * (1 - q1) ≤ lam / 4 := by linarith only [hL1]
    have h' : γ * PL * (1 - q1) ≤ lam / 4 * PL := by
      have := mul_le_mul_of_nonneg_right h0 hPL.le
      linarith only [this]
    exact mul_le_mul_of_nonneg_left h' hk0.le
  have p3 : C * K * (P2 - VB) ≤ K * PL * (lam / 4) := by
    have h1 : P2 - VB ≤ P2 * (1 - q2) := by linarith only [hVB2, e2]
    have h2 : C * Amax * (1 - q2) ≤ lam / 4 := by linarith only [hn₁ n hn₁n]
    have hq2' : 0 ≤ 1 - q2 := by linarith only [hq2]
    have h3 : C * (P2 * (1 - q2)) ≤ C * (Amax * PL * (1 - q2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP2A hq2') hC
    have h4 : C * (P2 - VB) ≤ C * (P2 * (1 - q2)) := mul_le_mul_of_nonneg_left h1 hC
    have h5 : C * (Amax * PL * (1 - q2)) ≤ PL * (lam / 4) := by
      have := mul_le_mul_of_nonneg_right h2 hPL.le
      linarith only [this]
    have h6 : C * (P2 - VB) ≤ PL * (lam / 4) := by linarith only [h3, h4, h5]
    have := mul_le_mul_of_nonneg_left h6 hk0.le
    linarith only [this]
  have p4 : C * K * (VO - PL) ≤ K * PL * (lam / 4) := by
    have h1 : C * (VO - PL) ≤ C * (PL * q3 - PL) :=
      mul_le_mul_of_nonneg_left (by linarith only [hVO, e3]) hC
    have h2 : C * (PL * q3 - PL) ≤ PL * (lam / 4) := by
      have h' : C * q3 - C ≤ lam / 4 := by linarith only [hL3]
      have := mul_le_mul_of_nonneg_right h' hPL.le
      linarith only [this]
    have h6 : C * (VO - PL) ≤ PL * (lam / 4) := by linarith only [h1, h2]
    have := mul_le_mul_of_nonneg_left h6 hk0.le
    linarith only [this]
  have p5 : 2 * η' * (n : ℝ) ^ N ≤ lam * K / 4 * PL := by
    have := mul_le_mul_of_nonneg_left hnN hη'.le
    linarith only [this, hη'e]
  have p6 : K * (lam * P2) ≤ K * (lam * Amax * PL) := by
    have := mul_le_mul_of_nonneg_left hP2A hlam.le
    exact mul_le_mul_of_nonneg_left (by linarith only [this]) hk0.le
  have p7 : K * (δ * (P2 - PL * q1)) ≤ K * (δ * Amax * PL) := by
    have h0 := mul_nonneg hPL.le hq10
    have h1 : P2 - PL * q1 ≤ Amax * PL := by linarith only [hP2A, h0]
    have := mul_le_mul_of_nonneg_left h1 hδ
    exact mul_le_mul_of_nonneg_left (by linarith only [this]) hk0.le
  have hKS := mul_le_mul_of_nonneg_left hSB hk0.le
  have hfin : K * (PL * (γ - (lam + δ) * Amax - lam)) ≤ K * 𝒮 (cube L w) := by
    linarith only [hlow, hB, hA, p1, p2, p3, p4, p5, p6, p7, hKS]
  rw [le_div_iff₀ hPL]
  have := le_of_mul_le_mul_left hfin hk0
  linarith only [this]

/-! ### The process: measurable versions and the good set -/

section Process

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (S : DynSystem P N) {𝒮 : Set (Sp N) → Ω → ℝ}

theorem cubeK_eq_cube (k : ℝ) : cubeK (N := N) k = cube k (fun _ => k / 2) := rfl

theorem isOpen_cubeK (k : ℝ) : IsOpen (cubeK (N := N) k) := isOpen_cube _ _

theorem isBounded_cubeK (k : ℝ) : Bornology.IsBounded (cubeK (N := N) k) := isBounded_cube _ _

theorem volume_real_cubeK (k : ℕ) : volume.real (cubeK (N := N) (k : ℝ)) = (k : ℝ) ^ N :=
  volume_real_cube (Nat.cast_nonneg k) _

/-- A measurable version of `𝒮(A)`. -/
noncomputable def smod (h : IsSubadditiveProcess S 𝒮) (A : Set (Sp N)) (hAo : IsOpen A)
    (hAb : Bornology.IsBounded A) : Ω → ℝ :=
  (h.integrable A hAo hAb).aestronglyMeasurable.mk _

theorem measurable_smod (h : IsSubadditiveProcess S 𝒮) (A : Set (Sp N)) (hAo : IsOpen A)
    (hAb : Bornology.IsBounded A) : Measurable (smod S h A hAo hAb) :=
  (h.integrable A hAo hAb).aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem smod_ae_eq (h : IsSubadditiveProcess S 𝒮) (A : Set (Sp N)) (hAo : IsOpen A)
    (hAb : Bornology.IsBounded A) : smod S h A hAo hAb =ᵐ[P] 𝒮 A :=
  (h.integrable A hAo hAb).aestronglyMeasurable.ae_eq_mk.symm

/-- The bounded measurable version of `𝒮(]0,k[ᴺ)`. -/
noncomputable def fmod (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k : ℕ) : Ω → ℝ :=
  fun ω => max 0 (min (C * (k : ℝ) ^ N)
    (smod S h (cubeK (k : ℝ)) (isOpen_cubeK _) (isBounded_cubeK _) ω))

theorem measurable_fmod (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k : ℕ) :
    Measurable (fmod S h C k) :=
  measurable_const.max (measurable_const.min (measurable_smod S h _ _ _))

theorem fmod_nonneg (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ fmod S h C k ω := le_max_left _ _

theorem abs_fmod_le (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (ω : Ω) :
    |fmod S h C k ω| ≤ C * (k : ℝ) ^ N := by
  rw [abs_of_nonneg (fmod_nonneg S h C k ω)]
  exact max_le (by positivity) (min_le_left _ _)

theorem fmod_ae_eq (h : IsSubadditiveProcess S 𝒮) {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) (k : ℕ) :
    fmod S h C k =ᵐ[P] 𝒮 (cubeK (k : ℝ)) := by
  filter_upwards [smod_ae_eq S h (cubeK (k : ℝ)) (isOpen_cubeK _) (isBounded_cubeK _), hbd]
    with ω h1 h2
  have h3 := h2 _ (isOpen_cubeK (k : ℝ)) (isBounded_cubeK _)
  rw [volume_real_cubeK] at h3
  simp only [fmod, h1]
  rw [min_eq_right h3.2, max_eq_right h3.1]

theorem cube_eq_image (L : ℝ) (c : Fin N → ℤ) (w : Sp N) :
    cube L (w + zcast c) = (fun x => x + zcast c) '' cube L w := by
  ext x
  constructor
  · intro hx
    refine ⟨x - zcast c, ?_, by simp⟩
    rw [mem_cube_iff] at hx ⊢
    intro i; simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
    constructor <;> linarith [(hx i).1, (hx i).2]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_cube_iff] at hy ⊢
    intro i; simp only [Pi.add_apply]
    constructor <;> linarith [(hy i).1, (hy i).2]

/-- The good set: subadditivity and bounds, covariance, and the identification of `𝒮(cell)` with
`fₖ ∘ T_z`, all at once. -/
theorem ae_good (h : IsSubadditiveProcess S 𝒮) {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) :
    ∀ᵐ ω ∂P, SubaddAt (fun A => 𝒮 A ω) C ∧
      (∀ (k : ℕ) (z : Fin N → ℤ), 𝒮 (kcell k z) ω = fmod S h C k (S.T z ω)) ∧
      (∀ (L : ℝ) (w : Sp N) (c : Fin N → ℤ), 𝒮 (cube L (w + zcast c)) ω = 𝒮 (cube L w) (S.T c ω)) := by
  have hfm : ∀ᵐ ω ∂P, ∀ (k : ℕ) (z : Fin N → ℤ),
      fmod S h C k (S.T z ω) = 𝒮 (cubeK (k : ℝ)) (S.T z ω) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro z
    exact (S.preserving z).quasiMeasurePreserving.ae (fmod_ae_eq S h hbd k)
  filter_upwards [h.subadd, h.covariant, hbd, hfm] with ω hsub hcov hb hf
  refine ⟨⟨fun A B C' hAo hAb hBo hCo hBA hCA hBC hnull => hsub A B C' hAo hAb hBo hCo hBA hCA
    hBC hnull, fun A hAo hAb => hb A hAo hAb⟩, fun k z => ?_, fun L w c => ?_⟩
  · rw [hf k z, kcell_eq_image, hcov _ (isOpen_cubeK _) (isBounded_cubeK _) z]
  · rw [cube_eq_image, hcov _ (isOpen_cube _ _) (isBounded_cube _ _) c]

theorem sum_boxZ_shift {M : Type*} [AddCommMonoid M] (g : (Fin N → ℤ) → M) (p q c : Fin N → ℤ) :
    ∑ z ∈ boxZ (p + c) (q + c), g z = ∑ z ∈ boxZ p q, g (z + c) := by
  refine Finset.sum_nbij' (fun z => z - c) (fun z => z + c) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, mem_boxZ] at hz ⊢
    intro i; have := hz i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  · intro z hz
    simp only [Finset.mem_coe, mem_boxZ] at hz ⊢
    intro i; have := hz i; simp only [Pi.add_apply] at this ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _; simp

theorem boxIn_zcast (k n : ℕ) (c : Fin N → ℤ) :
    boxZ (inLo (2 * (n : ℝ)) (zcast c)) (inHi k (2 * (n : ℝ)) (zcast c)) =
      boxZ (inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) + c)
        (inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) + c) := by
  congr 1
  · rw [inLo_zcast, inLo_zcast]; funext i; simp; ring
  · rw [inHi_zcast, inHi_zcast]; funext i; simp only [Pi.add_apply, Pi.zero_apply]
    rw [← max_add_add_right]; congr 1 <;> ring

/-- The measurable excess on `(-n,n)ᴺ`. -/
noncomputable def gmod (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  ∑ z ∈ boxZ (inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
      (inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))), fmod S h C k (S.T z ω) -
    (k : ℝ) ^ N * smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (isOpen_cube _ _)
      (isBounded_cube _ _) ω

theorem measurable_gmod (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k n : ℕ) :
    Measurable (gmod S h C k n) :=
  (Finset.measurable_sum _ fun z _ => (measurable_fmod S h C k).comp (S.measurable_T z)).sub
    ((measurable_smod S h _ _ _).const_mul _)

theorem ae_smod_shift (h : IsSubadditiveProcess S 𝒮) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (c : Fin N → ℤ),
      smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (isOpen_cube _ _) (isBounded_cube _ _)
        (S.T c ω) = 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (S.T c ω) := by
  rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro c
  exact (S.preserving c).quasiMeasurePreserving.ae (smod_ae_eq S h _ _ _)

theorem gmod_shift (h : IsSubadditiveProcess S 𝒮) {C : ℝ} {ω : Ω}
    (hcell : ∀ (k : ℕ) (z : Fin N → ℤ), 𝒮 (kcell k z) ω = fmod S h C k (S.T z ω))
    (hcube : ∀ (L : ℝ) (w : Sp N) (c : Fin N → ℤ),
      𝒮 (cube L (w + zcast c)) ω = 𝒮 (cube L w) (S.T c ω))
    (hsm : ∀ (n : ℕ) (c : Fin N → ℤ),
      smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (isOpen_cube _ _) (isBounded_cube _ _)
        (S.T c ω) = 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (S.T c ω))
    (k n : ℕ) (c : Fin N → ℤ) :
    gmod S h C k n (S.T c ω) = SubaddAt.gexc (fun A => 𝒮 A ω) k n c := by
  simp only [gmod, SubaddAt.gexc]
  rw [hsm n c, ← hcube, boxIn_zcast k n c, sum_boxZ_shift _ _ _ c]
  have e : zcast (0 : Fin N → ℤ) + zcast c = zcast c := by funext i; simp
  rw [e]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hcell, S.T_add]


/-! ### Expectations -/

/-- `𝔼 𝒮(]0,k[ᴺ)`. -/
noncomputable def expS (𝒮 : Set (Sp N) → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, 𝒮 (cubeK (k : ℝ)) ω ∂P

/-- `Γ = inf_{m ≥ 1} 𝔼 𝒮(]0,m[ᴺ)/mᴺ`. -/
noncomputable def gammaS (𝒮 : Set (Sp N) → Ω → ℝ) (P : Measure Ω) : ℝ :=
  ⨅ m : ℕ, expS 𝒮 P (m + 1) / ((m : ℝ) + 1) ^ N

theorem expS_nonneg {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) (k : ℕ) : 0 ≤ expS 𝒮 P k :=
  integral_nonneg_of_ae (hbd.mono fun ω h => (h _ (isOpen_cubeK _) (isBounded_cubeK _)).1)

theorem gammaS_le {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) {m : ℕ} (hm : 1 ≤ m) :
    gammaS 𝒮 P ≤ expS 𝒮 P m / (m : ℝ) ^ N := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := ciInf_le (f := fun m : ℕ => expS 𝒮 P (m + 1) / ((m : ℝ) + 1) ^ N)
    ⟨0, fun _ ⟨j, hj⟩ => hj ▸ div_nonneg (expS_nonneg hbd _) (by positivity)⟩ m'
  unfold gammaS
  push_cast
  exact this

theorem gammaS_nonneg {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) : 0 ≤ gammaS 𝒮 P :=
  le_ciInf fun m => div_nonneg (expS_nonneg hbd _) (by positivity)

theorem integral_fmod (h : IsSubadditiveProcess S 𝒮) {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) (k : ℕ) :
    ∫ ω, fmod S h C k ω ∂P = expS 𝒮 P k := integral_congr_ae (fmod_ae_eq S h hbd k)

theorem integral_cube_centred (h : IsSubadditiveProcess S 𝒮) (n : ℕ) :
    ∫ ω, 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω ∂P = expS 𝒮 P (2 * n) := by
  have e : cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) =
      (fun x => x + zcast (fun _ => -(n : ℤ))) '' cubeK ((2 * n : ℕ) : ℝ) := by
    rw [cubeK_eq_cube, ← cube_eq_image]
    congr 1
    · push_cast; ring
    · funext i; simp
  have hcov : ∀ᵐ ω ∂P, 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω =
      𝒮 (cubeK ((2 * n : ℕ) : ℝ)) (S.T (fun _ => -(n : ℤ)) ω) := by
    filter_upwards [h.covariant] with ω hω
    rw [e]; exact hω _ (isOpen_cubeK _) (isBounded_cubeK _) _
  rw [integral_congr_ae hcov, expS]
  exact integral_comp_of_measurePreserving (S.preserving _)
    (h.integrable _ (isOpen_cubeK _) (isBounded_cubeK _)).aestronglyMeasurable

theorem integral_gmod_le (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∫ ω, gmod S h C k n ω ∂P ≤
      (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N * (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P) := by
  have hfi : ∀ z : Fin N → ℤ, Integrable (fun ω => fmod S h C k (S.T z ω)) P := fun z =>
    ((S.preserving z).integrable_comp (measurable_fmod S h C k).aestronglyMeasurable).2
      (Integrable.of_bound (measurable_fmod S h C k).aestronglyMeasurable (C * (k : ℝ) ^ N)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_fmod_le S h hC k ω))
  have hsi := (h.integrable _ (isOpen_cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
    (isBounded_cube _ _))
  have hsmi : Integrable (smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
      (isOpen_cube _ _) (isBounded_cube _ _)) P := hsi.congr (smod_ae_eq S h _ _ _).symm
  unfold gmod
  rw [integral_sub (integrable_finset_sum _ fun z _ => hfi z) (hsmi.const_mul _),
    integral_finset_sum _ fun z _ => hfi z, integral_const_mul,
    integral_congr_ae (smod_ae_eq S h _ _ _), integral_cube_centred S h n]
  have h1 : ∀ z : Fin N → ℤ, ∫ ω, fmod S h C k (S.T z ω) ∂P = expS 𝒮 P k := fun z => by
    rw [integral_comp_of_measurePreserving (S.preserving z)
      (measurable_fmod S h C k).aestronglyMeasurable, integral_fmod S h hbd k]
  simp only [h1, Finset.sum_const, nsmul_eq_mul]
  have hk0 : (0 : ℝ) < (k : ℝ) ^ N := by positivity
  have hcard : ((boxZ (inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
      (inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))).card : ℝ) ≤ (2 * (n : ℝ)) ^ N := by
    rw [card_boxZ (inLo_le_inHi k _ _)]; exact volZ_in_le hk (by positivity) _
  have hΓ : gammaS 𝒮 P * (2 * (n : ℝ)) ^ N ≤ expS 𝒮 P (2 * n) := by
    have := gammaS_le hbd (m := 2 * n) (by omega)
    rw [le_div_iff₀ (by positivity)] at this
    push_cast at this; exact this
  have he := expS_nonneg hbd (P := P) k
  have e2 : (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N * (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P) =
      (2 * (n : ℝ)) ^ N * expS 𝒮 P k - (k : ℝ) ^ N * (gammaS 𝒮 P * (2 * (n : ℝ)) ^ N) := by
    field_simp
  rw [e2]
  have := mul_le_mul_of_nonneg_right hcard he
  have := mul_le_mul_of_nonneg_left hΓ hk0.le
  linarith

theorem integrable_gmod (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 ≤ C) (k n : ℕ) :
    Integrable (gmod S h C k n) P := by
  have hfi : ∀ z : Fin N → ℤ, Integrable (fun ω => fmod S h C k (S.T z ω)) P := fun z =>
    ((S.preserving z).integrable_comp (measurable_fmod S h C k).aestronglyMeasurable).2
      (Integrable.of_bound (measurable_fmod S h C k).aestronglyMeasurable (C * (k : ℝ) ^ N)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_fmod_le S h hC k ω))
  have hsmi : Integrable (smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
      (isOpen_cube _ _) (isBounded_cube _ _)) P :=
    (h.integrable _ (isOpen_cube _ _) (isBounded_cube _ _)).congr (smod_ae_eq S h _ _ _).symm
  exact (integrable_finset_sum _ fun z _ => hfi z).sub (hsmi.const_mul _)

theorem tendsto_ratio_one (M : ℕ) (a : ℝ) :
    Tendsto (fun R : ℕ => (2 * ((R : ℝ) + M) + a) / (2 * (R : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℕ => (2 * (M : ℝ) + a) / 2 * (1 / (R : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul ((2 * (M : ℝ) + a) / 2)
  have h2 := h1.const_add 1
  rw [add_zero] at h2
  refine h2.congr' (eventually_atTop.2 ⟨1, fun R hR => ?_⟩)
  have : (0 : ℝ) < R := by exact_mod_cast hR
  field_simp; ring

/-- **The maximal inequality**: `ℙ(∃ n ∈ [m₀, M], excess on (-n,n)ᴺ > λ kᴺ (2n)ᴺ) ≤ 2·3ᴺ δₖ/λ`. -/
theorem measureReal_maxSet_le (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    {m₀ : ℕ} (hm₀1 : 1 ≤ m₀)
    (hm₀ : ∀ n : ℕ, m₀ ≤ n → C * ((2 * (n : ℝ) + k + 3) ^ N - (2 * (n : ℝ)) ^ N) ≤
      lam / 2 * (2 * (n : ℝ)) ^ N) (M : ℕ) :
    P.real {ω | ∃ n ∈ Finset.Icc m₀ M, lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N <
      gmod S h C k n ω} ≤ 2 * 3 ^ N / lam * (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P) := by
  classical
  set E := {ω | ∃ n ∈ Finset.Icc m₀ M, lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N <
      gmod S h C k n ω}
  have hEm : MeasurableSet E := by
    have : E = ⋃ n ∈ Finset.Icc m₀ M, {ω | lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N <
        gmod S h C k n ω} := by ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun n _ =>
      measurableSet_lt measurable_const (measurable_gmod S h C k n)
  set δ := expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P
  have hk0 : (0 : ℝ) < (k : ℝ) ^ N := by positivity
  -- the estimate for each `R₀`
  have claim : ∀ R₀ : ℕ, k + 1 ≤ R₀ → lam / 2 * (k : ℝ) ^ N * (2 * (R₀ : ℝ)) ^ N * P.real E ≤
      3 ^ N * ((k : ℝ) ^ N * (2 * ((R₀ : ℝ) + M)) ^ N * δ + C * (k : ℝ) ^ N *
        ((2 * ((R₀ : ℝ) + M)) ^ N - (2 * ((R₀ : ℝ) + M) - k - 1) ^ N)) := by
    intro R₀ hR₀
    set box := boxZ (fun _ => -(R₀ : ℤ)) (fun _ => (R₀ : ℤ))
    set nB := R₀ + M
    have hpt : ∀ᵐ ω ∂P, lam / 2 * (k : ℝ) ^ N *
        ∑ c ∈ box, E.indicator (fun _ => (1 : ℝ)) (S.T c ω) ≤
        3 ^ N * (gmod S h C k nB ω + C * (k : ℝ) ^ N *
          ((2 * (nB : ℝ)) ^ N - (2 * (nB : ℝ) - k - 1) ^ N)) := by
      filter_upwards [ae_good S h hbd, ae_smod_shift S h] with ω ⟨hsub, hcell, hcube⟩ hsm
      set J := box.filter fun c => S.T c ω ∈ E
      set n : (Fin N → ℤ) → ℕ := fun c => if hc : S.T c ω ∈ E then hc.choose else m₀
      have hn : ∀ c ∈ J, m₀ ≤ n c ∧ n c ≤ M ∧
          lam * (k : ℝ) ^ N * (2 * (n c : ℝ)) ^ N < gmod S h C k (n c) (S.T c ω) := by
        intro c hc
        have hcE := (Finset.mem_filter.1 hc).2
        have hspec := hcE.choose_spec
        simp only [n, dif_pos hcE]
        exact ⟨(Finset.mem_Icc.1 hspec.1).1, (Finset.mem_Icc.1 hspec.1).2, hspec.2⟩
      have hnn : ∀ z, 0 ≤ 𝒮 (kcell k z) ω := fun z =>
        (hsub.bnd _ (isOpen_kcell k z) (isBounded_kcell k z)).1
      have hmc := hsub.maximal_count hC.le hk hlam hm₀1 hm₀ (le_refl (R₀ + M)) hnn J
        (Finset.filter_subset _ _) n (fun c hc => ⟨(hn c hc).1, (hn c hc).2.1⟩)
        (fun c hc => by rw [← gmod_shift S h hcell hcube hsm]; exact (hn c hc).2.2)
      have hg0 : SubaddAt.gexc (fun A => 𝒮 A ω) k nB 0 = gmod S h C k nB ω := by
        rw [← gmod_shift S h hcell hcube hsm, S.T_zero]
      rw [hg0] at hmc
      have hcardJ : (J.card : ℝ) = ∑ c ∈ box, E.indicator (fun _ => (1 : ℝ)) (S.T c ω) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : S.T c ω ∈ E
        · simp [hc]
        · simp [hc]
      rw [← hcardJ]
      refine hmc.trans ?_
      have hv : (2 * (nB : ℝ) - k - 1) ^ N ≤
          volZ (inLo (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ)))
            (inHi k (2 * (nB : ℝ)) (zcast (0 : Fin N → ℤ))) := by
        refine volZ_in_ge ?_ _
        have : ((k : ℝ) + 1) ≤ R₀ := by exact_mod_cast hR₀
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        push_cast [nB]; linarith
      gcongr
    set cst : ℝ := C * (k : ℝ) ^ N * ((2 * (nB : ℝ)) ^ N - (2 * (nB : ℝ) - k - 1) ^ N)
    have hci : ∀ c : Fin N → ℤ, Integrable (fun ω => E.indicator (fun _ => (1 : ℝ)) (S.T c ω)) P :=
      fun c => ((S.preserving c).integrable_comp
        ((measurable_const.indicator hEm).aestronglyMeasurable)).2
          ((integrable_const (1 : ℝ)).indicator hEm)
    have hfi : Integrable (fun ω => lam / 2 * (k : ℝ) ^ N *
        ∑ c ∈ box, E.indicator (fun _ => (1 : ℝ)) (S.T c ω)) P :=
      (integrable_finset_sum _ fun c _ => hci c).const_mul _
    have hgi : Integrable (fun ω => 3 ^ N * (gmod S h C k nB ω + cst)) P :=
      ((integrable_gmod S h hC.le k nB).add (integrable_const cst)).const_mul _
    have hint := integral_mono_ae hfi hgi hpt
    rw [integral_const_mul, integral_finset_sum _ fun c _ => hci c, integral_const_mul, integral_add (integrable_gmod S h hC.le k nB) (integrable_const _),
      integral_const] at hint
    have hc1 : ∀ c : Fin N → ℤ, ∫ ω, E.indicator (fun _ => (1 : ℝ)) (S.T c ω) ∂P = P.real E :=
      fun c => by
        rw [integral_comp_of_measurePreserving (S.preserving c)
          (measurable_const.indicator hEm).aestronglyMeasurable, integral_indicator hEm,
          setIntegral_const, smul_eq_mul, mul_one]
    simp only [hc1, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, probReal_univ,
      one_mul] at hint
    have hbox : (box.card : ℝ) = (2 * (R₀ : ℝ)) ^ N := by
      rw [card_boxZ (fun i => by simp), volZ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring_nf
    rw [hbox] at hint
    have hg := integral_gmod_le S h hC.le hbd hk (n := nB) (by omega)
    push_cast [nB] at hint hg ⊢
    have h3 : (0 : ℝ) ≤ 3 ^ N := by positivity
    calc _ = lam / 2 * (k : ℝ) ^ N * ((2 * (R₀ : ℝ)) ^ N * P.real E) := by ring
      _ ≤ _ := hint
      _ ≤ _ := by
        gcongr
        exact le_of_eq (by simp only [cst, nB]; push_cast; ring)
  -- the limit `R₀ → ∞`
  set a : ℝ := 2 * 3 ^ N / lam
  set r1 : ℕ → ℝ := fun R₀ => (2 * ((R₀ : ℝ) + M) + 0) / (2 * (R₀ : ℝ))
  set r2 : ℕ → ℝ := fun R₀ => (2 * ((R₀ : ℝ) + M) + (-(k : ℝ) - 1)) / (2 * (R₀ : ℝ))
  have t1 : Tendsto (fun R₀ => r1 R₀ ^ N) atTop (𝓝 (1 ^ N)) := (tendsto_ratio_one M 0).pow N
  have t2 : Tendsto (fun R₀ => r2 R₀ ^ N) atTop (𝓝 (1 ^ N)) :=
    (tendsto_ratio_one M (-(k : ℝ) - 1)).pow N
  have hlim := ((t1.mul_const δ).add ((t1.sub t2).const_mul C)).const_mul a
  simp only [one_pow, sub_self, mul_zero, add_zero, one_mul] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨k + 1, fun R₀ hR₀ => ?_⟩)
  have hR : (0 : ℝ) < R₀ := by exact_mod_cast (by omega : 0 < R₀)
  have hc := claim R₀ hR₀
  have hpos : (0 : ℝ) < lam / 2 * (k : ℝ) ^ N * (2 * (R₀ : ℝ)) ^ N := by positivity
  rw [← le_div_iff₀' hpos] at hc
  refine hc.trans (le_of_eq ?_)
  simp only [a, r1, r2, add_zero, div_pow]
  field_simp
  ring

/-! ### The lower bound on the centred integer cubes -/

theorem exists_m0 {C : ℝ} (hC : 0 ≤ C) (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ n : ℕ, m₀ ≤ n →
      C * ((2 * (n : ℝ) + k + 3) ^ N - (2 * (n : ℝ)) ^ N) ≤ lam / 2 * (2 * (n : ℝ)) ^ N := by
  have ht := (tendsto_ratio_pow_nat (N := N) ((k : ℝ) + 3)).const_mul C
  rw [mul_one] at ht
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show C < C + lam / 2 by linarith)))
  refine ⟨max m 1, le_max_right _ _, fun n hn => ?_⟩
  have h1 := hm n ((le_max_left _ _).trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hpos : (0 : ℝ) < (2 * (n : ℝ)) ^ N := by positivity
  have e : (2 * (n : ℝ) + k + 3) ^ N =
      (2 * (n : ℝ)) ^ N * ((2 * (n : ℝ) + ((k : ℝ) + 3)) / (2 * (n : ℝ))) ^ N := by
    rw [div_pow, mul_div_cancel₀ _ hpos.ne']; ring_nf
  rw [e]
  have := mul_le_mul_of_nonneg_left h1.le hpos.le
  nlinarith

theorem exists_delta_small {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P < ε := by
  have hlt : gammaS 𝒮 P < gammaS 𝒮 P + ε := by linarith
  obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (f := fun m : ℕ => expS 𝒮 P (m + 1) /
    ((m : ℝ) + 1) ^ N) hlt
  refine ⟨m + 1, by omega, ?_⟩
  push_cast
  linarith

/-- The conditional expectations of the cell values. -/
noncomputable def ceS (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (k : ℕ) : Ω → ℝ :=
  P[fmod S h C k | S.invSigma]

/-- `γ(ω) = inf_{k ≥ 1} 𝔼^𝓘 fₖ(ω)/kᴺ`. -/
noncomputable def gammaOm (h : IsSubadditiveProcess S 𝒮) (C : ℝ) (ω : Ω) : ℝ :=
  ⨅ k : ℕ, ceS S h C (k + 1) ω / ((k : ℝ) + 1) ^ N

theorem gammaOm_le (h : IsSubadditiveProcess S 𝒮) (C : ℝ) {ω : Ω}
    (hce : ∀ k, 0 ≤ ceS S h C k ω) {k : ℕ} (hk : 1 ≤ k) :
    gammaOm S h C ω ≤ ceS S h C k ω / (k : ℝ) ^ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have := ciInf_le (f := fun m : ℕ => ceS S h C (m + 1) ω / ((m : ℝ) + 1) ^ N)
    ⟨0, fun _ ⟨j, hj⟩ => hj ▸ div_nonneg (hce _) (by positivity)⟩ m
  unfold gammaOm; push_cast; exact this

theorem gammaOm_nonneg (h : IsSubadditiveProcess S 𝒮) (C : ℝ) {ω : Ω}
    (hce : ∀ k, 0 ≤ ceS S h C k ω) : 0 ≤ gammaOm S h C ω :=
  le_ciInf fun m => div_nonneg (hce _) (by positivity)

theorem ae_ceS_nonneg (h : IsSubadditiveProcess S 𝒮) (C : ℝ) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ ceS S h C k ω := by
  rw [ae_all_iff]; intro k
  exact condExp_nonneg (Eventually.of_forall fun ω => fmod_nonneg S h C k ω)

theorem ae_MP (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ,
      (∀ i, p i ≤ q i) → (∀ i, -(D : ℤ) ≤ p i ∧ q i ≤ D) →
        |∑ z ∈ boxZ p q, fmod S h C k (S.T z ω) - volZ p q * ceS S h C k ω| ≤ η * D ^ N := by
  rw [ae_all_iff]; intro k
  exact ae_boxSum_uniform S (measurable_fmod S h C k) (abs_fmod_le S h hC k)

/-- **The lower bound on the centred integer cubes** `(-n,n)ᴺ`: for a.e. `ω`,
`liminf 𝒮((-n,n)ᴺ)(ω)/(2n)ᴺ ≥ γ(ω)` (maximal inequality, `inf_k δₖ = 0`). -/
theorem ae_lower_centred (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
      0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A) :
    ∀ᵐ ω ∂P, ∀ lam > 0, ∀ᶠ n : ℕ in atTop,
      (gammaOm S h C ω - lam) * (2 * (n : ℝ)) ^ N ≤
        𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω := by
  -- reduce to `lam = 3/(j+1)`
  suffices hj : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (gammaOm S h C ω - 3 / ((j : ℝ) + 1)) * (2 * (n : ℝ)) ^ N ≤
        𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω by
    filter_upwards [ae_all_iff.2 hj] with ω hω lam hlam
    obtain ⟨j, hj'⟩ := exists_nat_one_div_lt (show 0 < lam / 3 by positivity)
    filter_upwards [hω j] with n hn
    refine le_trans ?_ hn
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 3 / ((j : ℝ) + 1) < lam := by
      have e : 3 / ((j : ℝ) + 1) = 3 * (1 / ((j : ℝ) + 1)) := by ring
      rw [e]; linarith
    linarith
  intro j
  set lam : ℝ := 1 / ((j : ℝ) + 1)
  have hlam : 0 < lam := by positivity
  have h3 : 3 / ((j : ℝ) + 1) = 3 * lam := by simp only [lam]; ring
  set B := {ω | ¬ ∀ᶠ n : ℕ in atTop, (gammaOm S h C ω - 3 / ((j : ℝ) + 1)) *
    (2 * (n : ℝ)) ^ N ≤ 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω}
  -- the good set
  have hgood := (ae_good S h hbd).and ((ae_smod_shift S h).and ((ae_MP S h hC.le).and
    (ae_ceS_nonneg S h C)))
  set G := {ω | SubaddAt (fun A => 𝒮 A ω) C ∧
      (∀ (k : ℕ) (z : Fin N → ℤ), 𝒮 (kcell k z) ω = fmod S h C k (S.T z ω)) ∧
      (∀ (L : ℝ) (w : Sp N) (c : Fin N → ℤ), 𝒮 (cube L (w + zcast c)) ω =
        𝒮 (cube L w) (S.T c ω))} ∩
    ({ω | ∀ (n : ℕ) (c : Fin N → ℤ),
      smod S h (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (isOpen_cube _ _) (isBounded_cube _ _)
        (S.T c ω) = 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) (S.T c ω)} ∩
    ({ω | ∀ k : ℕ, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ,
      (∀ i, p i ≤ q i) → (∀ i, -(D : ℤ) ≤ p i ∧ q i ≤ D) →
        |∑ z ∈ boxZ p q, fmod S h C k (S.T z ω) - volZ p q * ceS S h C k ω| ≤ η * D ^ N} ∩
      {ω | ∀ k, 0 ≤ ceS S h C k ω}))
  have hGc : P Gᶜ = 0 := ae_iff.1 hgood
  -- for every `k`, `B ⊆ Gᶜ ∪ ⋃_M E_M`
  have hbound : ∀ k : ℕ, 1 ≤ k → P B ≤ ENNReal.ofReal (2 * 3 ^ N / lam *
      (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P)) := by
    intro k hk
    obtain ⟨m₀, hm₀1, hm₀⟩ := exists_m0 (N := N) hC.le k hlam
    set E : ℕ → Set Ω := fun M => {ω | ∃ n ∈ Finset.Icc m₀ M,
      lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N < gmod S h C k n ω}
    have hEmono : Monotone E := fun M M' hMM' ω ⟨n, hn, hlt⟩ =>
      ⟨n, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2.trans hMM'⟩, hlt⟩
    have hEM : ∀ M, P (E M) ≤ ENNReal.ofReal (2 * 3 ^ N / lam *
        (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P)) := fun M => by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal
        (measureReal_maxSet_le S h hC hbd hk hlam hm₀1 hm₀ M)
    have hsub : B ⊆ Gᶜ ∪ ⋃ M, E M := by
      intro ω hωB
      by_contra hc
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, not_exists] at hc
      obtain ⟨hG, hE⟩ := hc
      obtain ⟨⟨hsubω, hcell, hcube⟩, hsm, hmp, hce⟩ := hG
      apply hωB
      -- the excess is small for `n ≥ m₀`
      have hex : ∀ n : ℕ, m₀ ≤ n → SubaddAt.gexc (fun A => 𝒮 A ω) k n 0 ≤
          lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N := fun n hn => by
        have := hE n
        simp only [E, mem_setOf_eq, not_exists, not_and, not_lt] at this
        have h1 := this n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
        rwa [← S.T_zero ω, gmod_shift S h hcell hcube hsm] at h1
      have hk0 : (0 : ℝ) < (k : ℝ) ^ N := by positivity
      set ck := ceS S h C k ω
      have hck0 : 0 ≤ ck := hce k
      have hγk : gammaOm S h C ω ≤ ck / (k : ℝ) ^ N := gammaOm_le S h C hce hk
      obtain ⟨R, hR⟩ := hmp k (lam * (k : ℝ) ^ N * 2 ^ N) (by positivity)
      have hq := ((tendsto_ratio_pow_nat (N := N) (-(k : ℝ) - 1)).const_mul ck)
      rw [mul_one] at hq
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hq.eventually (lt_mem_nhds
        (show ck - lam * (k : ℝ) ^ N < ck by nlinarith)))
      filter_upwards [eventually_ge_atTop (max (max m₀ R) (max n₁ k))] with n hn
      have hnm₀ : m₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
      have hnR : R ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hnk : k ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hnk
      have hboxB : ∀ i, -(n : ℤ) ≤ inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) i ∧
          inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)) i ≤ n := fun i => by
        rw [inLo_zcast, inHi_zcast]
        simp only [Pi.zero_apply, zero_sub, zero_add]
        exact ⟨le_refl _, max_le (by omega) (by omega)⟩
      have hmpB := (abs_le.1 (hR n hnR _ _ (inLo_le_inHi k _ _) hboxB)).1
      have hgex := hex n hnm₀
      simp only [SubaddAt.gexc, hcell] at hgex
      set VB := volZ (inLo (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
        (inHi k (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ)))
      have hk2n : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hnk
        linarith
      have hVB2 : (2 * (n : ℝ) - k - 1) ^ N ≤ VB := volZ_in_ge hk2n _
      have hP2 : (0 : ℝ) < (2 * (n : ℝ)) ^ N := by positivity
      set q2 := ((2 * (n : ℝ) + (-(k : ℝ) - 1)) / (2 * (n : ℝ))) ^ N
      have e2 : (2 * (n : ℝ) - k - 1) ^ N = (2 * (n : ℝ)) ^ N * q2 := by
        simp only [q2]; rw [div_pow, mul_div_cancel₀ _ hP2.ne']; ring_nf
      have hq2 : ck - lam * (k : ℝ) ^ N < ck * q2 := hn₁ n hnn₁
      have hnN : (lam * (k : ℝ) ^ N * 2 ^ N) * (n : ℝ) ^ N = lam * (k : ℝ) ^ N * (2 * (n : ℝ)) ^ N := by
        rw [mul_pow]; ring
      have h1 : VB * ck ≥ (2 * (n : ℝ)) ^ N * q2 * ck :=
        mul_le_mul_of_nonneg_right (by linarith only [hVB2, e2]) hck0
      have h2 : (2 * (n : ℝ)) ^ N * (ck * q2) ≥ (2 * (n : ℝ)) ^ N * (ck - lam * (k : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left hq2.le hP2.le
      have h3 : (k : ℝ) ^ N * ((gammaOm S h C ω - 3 / ((j : ℝ) + 1)) * (2 * (n : ℝ)) ^ N) ≤
          (2 * (n : ℝ)) ^ N * (ck - 3 * lam * (k : ℝ) ^ N) := by
        rw [h3]
        have : (k : ℝ) ^ N * gammaOm S h C ω ≤ ck := by
          rw [le_div_iff₀ hk0] at hγk; linarith only [hγk]
        nlinarith
      have hfin : (k : ℝ) ^ N * ((gammaOm S h C ω - 3 / ((j : ℝ) + 1)) * (2 * (n : ℝ)) ^ N) ≤
          (k : ℝ) ^ N * 𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω := by
        linarith only [h3, h1, h2, hmpB, hgex, hnN]
      exact le_of_mul_le_mul_left hfin hk0
    calc P B ≤ P (Gᶜ ∪ ⋃ M, E M) := measure_mono hsub
      _ ≤ P Gᶜ + P (⋃ M, E M) := measure_union_le _ _
      _ = ⨆ M, P (E M) := by rw [hGc, zero_add, hEmono.measure_iUnion]
      _ ≤ _ := iSup_le hEM
  -- `inf_k δₖ = 0`
  have hB0 : P B = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨k, hk, hδ⟩ := exists_delta_small (P := P) (𝒮 := 𝒮) hbd
      (show (0 : ℝ) < ε * lam / (2 * 3 ^ N) by positivity)
    refine (hbound k hk).trans ?_
    rw [zero_add]
    refine (ENNReal.ofReal_le_ofReal (show 2 * 3 ^ N / lam *
      (expS 𝒮 P k / (k : ℝ) ^ N - gammaS 𝒮 P) ≤ ε by
        have h' : (0 : ℝ) < 2 * 3 ^ N / lam := by positivity
        calc _ ≤ 2 * 3 ^ N / lam * (ε * lam / (2 * 3 ^ N)) :=
              mul_le_mul_of_nonneg_left hδ.le h'.le
          _ = ε := by field_simp)).trans (by simp)
  rw [ae_iff]
  exact hB0

/-! ### The theorem -/

theorem tendsto_ratio_cube (h : IsSubadditiveProcess S 𝒮) {C : ℝ} (hC : 0 < C) {ω : Ω}
    (hsub : SubaddAt (fun A => 𝒮 A ω) C)
    (hcell : ∀ (k : ℕ) (z : Fin N → ℤ), 𝒮 (kcell k z) ω = fmod S h C k (S.T z ω))
    (hmp : ∀ k : ℕ, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ,
      (∀ i, p i ≤ q i) → (∀ i, -(D : ℤ) ≤ p i ∧ q i ≤ D) →
        |∑ z ∈ boxZ p q, fmod S h C k (S.T z ω) - volZ p q * ceS S h C k ω| ≤ η * D ^ N)
    (hce : ∀ k, 0 ≤ ceS S h C k ω)
    (hK : ∀ lam > 0, ∀ᶠ n : ℕ in atTop, (gammaOm S h C ω - lam) * (2 * (n : ℝ)) ^ N ≤
      𝒮 (cube (2 * (n : ℝ)) (zcast (0 : Fin N → ℤ))) ω)
    {X : ℝ} (hX : 0 ≤ X) (w : ℝ → Sp N) (hw : ∀ L, 0 ≤ L → ∀ i, |w L i| ≤ L * X) :
    Tendsto (fun L => 𝒮 (cube L (w L)) ω / L ^ N) atTop (𝓝 (gammaOm S h C ω)) := by
  set γ := gammaOm S h C ω
  have hγ0 : 0 ≤ γ := gammaOm_nonneg S h C hce
  have hbdd : BddBelow (Set.range fun k : ℕ => ceS S h C (k + 1) ω / ((k : ℝ) + 1) ^ N) :=
    ⟨0, fun _ ⟨j, hj⟩ => hj ▸ div_nonneg (hce _) (by positivity)⟩
  have hex : ∀ ε > 0, ∃ k : ℕ, 1 ≤ k ∧ ceS S h C k ω / (k : ℝ) ^ N < γ + ε := fun ε hε => by
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (f := fun k : ℕ => ceS S h C (k + 1) ω /
      ((k : ℝ) + 1) ^ N) (show γ < γ + ε by linarith)
    exact ⟨m + 1, by omega, by push_cast; exact hm⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- lower bound
    set τ := γ - a
    have hτ : 0 < τ := by simp only [τ]; linarith
    set Amax := (2 * X + 4) ^ N
    have hA : 0 ≤ Amax := by positivity
    set lam := τ / (2 * (2 * Amax + 1))
    have hlam : 0 < lam := by positivity
    obtain ⟨k, hk, hck⟩ := hex lam hlam
    have hlow := hsub.lower_asymp hC.le hk (hcell k) (hce k) (hmp k) hX hγ0 hlam.le hck.le hK
      hlam
    filter_upwards [hlow, eventually_ge_atTop 0] with L hL hL0
    have h1 := hL (w L) (hw L hL0)
    have : (lam + lam) * Amax + lam < τ := by
      have e : (lam + lam) * Amax + lam = τ / 2 := by simp only [lam]; field_simp; ring
      rw [e]; linarith
    simp only [τ] at this
    linarith
  · -- upper bound
    obtain ⟨k, hk, hck⟩ := hex ((b - γ) / 2) (by linarith)
    have hup := hsub.upper_asymp hC.le hk (hcell k) (hce k) (hmp k) hX
      (show 0 < (b - γ) / 2 by linarith)
    filter_upwards [hup, eventually_ge_atTop 0] with L hL hL0
    have := hL (w L) (hw L hL0)
    linarith

/-- **Theorem `AK-Subadd-Theorem`** (subadditive ergodic theorem), for subadditive processes in
the sense of `IsSubadditiveProcess` (uniform version, see its docstring). -/
theorem citedSubadditiveErgodic.{u} (N : ℕ) : CitedSubadditiveErgodic.{u} N := by
  intro Ω mΩ P hP S 𝒮 h
  obtain ⟨C, hC, hbd⟩ := h.bounded
  have hceq : ∀ᵐ ω ∂P, ∀ k : ℕ, P[𝒮 (cubeK ((k : ℝ) + 1)) | S.invSigma] ω =
      ceS S h C (k + 1) ω := by
    rw [ae_all_iff]; intro k
    have := condExp_congr_ae (m := S.invSigma) (fmod_ae_eq S h hbd (k + 1))
    filter_upwards [this] with ω hω
    simp only [ceS, hω]; push_cast; rfl
  filter_upwards [ae_good S h hbd, ae_MP S h hC.le, ae_ceS_nonneg S h C,
    ae_lower_centred S h hC hbd, hceq] with ω ⟨hsub, hcell, _⟩ hmp hce hK hc
  intro ρ x hρ
  have hval : (⨅ k : ℕ, (P[𝒮 (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω / ((k : ℝ) + 1) ^ N) =
      gammaOm S h C ω := by
    simp only [hc]; rfl
  rw [hval]
  set X := (∑ i, |x i|) / ρ
  have hX : 0 ≤ X := div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hρ.le
  set w : ℝ → Sp N := fun L => (L / ρ) • x
  have hw : ∀ L, 0 ≤ L → ∀ i, |w L i| ≤ L * X := fun L hL i => by
    simp only [w, Pi.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_nonneg hL, abs_of_pos hρ]
    calc L / ρ * |x i| = L * (|x i| / ρ) := by ring
      _ ≤ L * X := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i)) hρ.le) hL
  have hF := tendsto_ratio_cube S h hC hsub hcell hmp hce hK hX w hw
  have hL : Tendsto (fun ε : ℝ => ρ / ε) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hρ
    simpa [div_eq_mul_inv] using this
  refine (hF.comp hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp, w]
  have e1 : ρ / ε / ρ = ε⁻¹ := by field_simp
  rw [e1, volume_real_cube (by positivity)]

end Process

end StochHomog
