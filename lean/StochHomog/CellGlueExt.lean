import StochHomog.CellAssembly
import StochHomog.Envelope

/-!
# Lemma 3.14, Step 3: the glued extension operator

Abstract form of Step 3: `O` open bounded, finitely many pairwise disjoint open cells `C_z ⊆ O`
containing compact holes `K_z`, `O_ε = O ∖ ⋃ K_z`, extension operators
`Q_z : W^{1,p}(C_z ∖ K_z) → W^{1,p}(C_z)` with constant `C ≥ 1`. Then
`P(v) := Q_z(v|_{C_z ∖ K_z})` in `C_z`, `:= v` in `R = O ∖ ⋃ C_z`, is an extension operator
`W^{1,p}(O_ε) → W^{1,p}(O)` with constant `C`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem sum_indicator_eq_of_mem {α ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    {A : ι → Set α} (hAd : (s : Set ι).PairwiseDisjoint A) (F : ι → α → E) {o : ι} (ho : o ∈ s)
    {x : α} (hx : x ∈ A o) : (∑ i ∈ s, (A i).indicator (F i)) x = F o x := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single o (fun j hj hjo => indicator_of_notMem
    (fun hxj => Set.disjoint_left.1 (hAd hj ho hjo) hxj hx) _) (fun h => absurd ho h),
    indicator_of_mem hx]

theorem IsExtension.cast {p : ℝ≥0∞} {O V V' : Set (Sp N)} {C : ℝ≥0}
    {P : W1p N m p V → W1p N m p O} (hP : IsExtension C P) (h : V = V') :
    IsExtension C (fun v : W1p N m p V' => P (W1p.cast h.symm v)) := by
  subst h
  exact ⟨fun v => hP.eq_on _, fun v => hP.bound _, fun v => hP.bound_grad _⟩

/-- **Lemma 3.14, Step 3** (abstract form). -/
theorem exists_glued_extension {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι : Type*}
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (Z : Finset ι) {Cc K : ι → Set (Sp N)} (hCo : ∀ z ∈ Z, IsOpen (Cc z))
    (hCO : ∀ z ∈ Z, Cc z ⊆ O) (hKc : ∀ z ∈ Z, IsCompact (K z)) (hKC : ∀ z ∈ Z, K z ⊆ Cc z)
    (hCd : (Z : Set ι).PairwiseDisjoint Cc) {C : ℝ≥0} (hC : 1 ≤ C)
    (Q : ∀ z, W1p N m p (Cc z \ K z) → W1p N m p (Cc z))
    (hQ : ∀ z ∈ Z, IsExtension C (Q z)) :
    ∃ P : W1p N m p (O \ ⋃ z ∈ Z, K z) → W1p N m p O, IsExtension C P ∧
      (∀ v, ∀ z ∈ Z, v.toFun =ᵐ[volume.restrict (Cc z \ K z)] 0 →
        (P v).toFun =ᵐ[volume.restrict (Cc z)] 0) ∧
      (∀ v, ∀ x ∈ O, (∀ z ∈ Z, x ∉ Cc z) → (P v).toFun x = v.toFun x) := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set Oε := O \ ⋃ z ∈ Z, K z with hOεdef
  set R := O \ ⋃ z ∈ Z, Cc z with hRdef
  -- measurability and topology
  have hKm : ∀ z ∈ Z, MeasurableSet (K z) := fun z hz => (hKc z hz).isClosed.measurableSet
  have hOεo : IsOpen Oε :=
    hOo.sdiff (Z.finite_toSet.isClosed_biUnion fun z hz => (hKc z hz).isClosed)
  have hOεb : Bornology.IsBounded Oε := hOb.subset sdiff_subset
  have hRm : MeasurableSet R :=
    hOo.measurableSet.diff (MeasurableSet.biUnion Z.countable_toSet fun z hz =>
      (hCo z hz).measurableSet)
  have hCsO : ∀ z ∈ Z, Cc z \ K z ⊆ Oε := by
    intro z hz x hx
    refine ⟨hCO z hz hx.1, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro z' hz' hxK
    by_cases hzz : z' = z
    · subst hzz; exact hx.2 hxK
    · exact Set.disjoint_left.1 (hCd hz' hz hzz) (hKC z' hz' hxK) hx.1
  have hRO : R ⊆ Oε := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro z hz hxK
    exact hx.2 (mem_biUnion hz (hKC z hz hxK))
  -- the pieces, indexed by `Option ι`
  set s : Finset (Option ι) := Finset.insertNone Z
  let A : Option ι → Set (Sp N) := fun o => o.elim R Cc
  let B : Option ι → Set (Sp N) := fun o => o.elim R (fun z => Cc z \ K z)
  have hAm : ∀ o ∈ s, MeasurableSet (A o) := by
    rintro (_ | z) ho
    · exact hRm
    · exact (hCo z (Finset.some_mem_insertNone.1 ho)).measurableSet
  have hBm : ∀ o ∈ s, MeasurableSet (B o) := by
    rintro (_ | z) ho
    · exact hRm
    · have hz := Finset.some_mem_insertNone.1 ho
      exact (hCo z hz).measurableSet.diff (hKm z hz)
  have hBA : ∀ o, B o ⊆ A o := by
    rintro (_ | z)
    · exact subset_rfl
    · exact sdiff_subset
  have hAd : (s : Set (Option ι)).PairwiseDisjoint A := by
    rintro (_ | z) ho (_ | z') ho' hne
    · exact absurd rfl hne
    · have hz' := Finset.some_mem_insertNone.1 ho'
      exact Set.disjoint_left.2 fun x hx hx' => hx.2 (mem_biUnion hz' hx')
    · have hz := Finset.some_mem_insertNone.1 ho
      exact Set.disjoint_right.2 fun x hx hx' => hx.2 (mem_biUnion hz hx')
    · exact hCd (Finset.some_mem_insertNone.1 ho) (Finset.some_mem_insertNone.1 ho')
        (fun h => hne (congrArg some h))
  have hBd : (s : Set (Option ι)).PairwiseDisjoint B := fun o ho o' ho' hne =>
    (hAd ho ho' hne).mono (hBA o) (hBA o')
  have hBO : ∀ o ∈ s, B o ⊆ Oε := by
    rintro (_ | z) ho
    · exact hRO
    · exact hCsO z (Finset.some_mem_insertNone.1 ho)
  -- the restrictions `v|_{C_z ∖ K_z}` and the values
  let vz : W1p N m p Oε → ∀ z ∈ Z, W1p N m p (Cc z \ K z) := fun v z hz =>
    v.restrict (hCsO z hz)
  let F : W1p N m p Oε → Option ι → Sp N → Tgt m := fun v o =>
    o.elim v.toFun (fun z => if hz : z ∈ Z then (Q z (vz v z hz)).toFun else 0)
  let G : W1p N m p Oε → Option ι → Sp N → Mat m N := fun v o =>
    o.elim v.grad (fun z => if hz : z ∈ Z then (Q z (vz v z hz)).grad else 0)
  let u : W1p N m p Oε → Sp N → Tgt m := fun v => ∑ o ∈ s, (A o).indicator (F v o)
  let g : W1p N m p Oε → Sp N → Mat m N := fun v => ∑ o ∈ s, (A o).indicator (G v o)
  have hnone : none ∈ s := Finset.none_mem_insertNone
  have hsome : ∀ z ∈ Z, some z ∈ s := fun z hz => Finset.some_mem_insertNone.2 hz
  -- values on the pieces
  have huR : ∀ v, ∀ x ∈ R, u v x = v.toFun x := fun v x hx =>
    sum_indicator_eq_of_mem s hAd (F v) hnone hx
  have hgR : ∀ v, ∀ x ∈ R, g v x = v.grad x := fun v x hx =>
    sum_indicator_eq_of_mem s hAd (G v) hnone hx
  have huC : ∀ v, ∀ z (hz : z ∈ Z), ∀ x ∈ Cc z, u v x = (Q z (vz v z hz)).toFun x :=
    fun v z hz x hx => by
      show (∑ o ∈ s, (A o).indicator (F v o)) x = _
      rw [sum_indicator_eq_of_mem s hAd (F v) (hsome z hz) hx]
      simp only [F, Option.elim_some, dif_pos hz]
  have hgC : ∀ v, ∀ z (hz : z ∈ Z), ∀ x ∈ Cc z, g v x = (Q z (vz v z hz)).grad x :=
    fun v z hz x hx => by
      show (∑ o ∈ s, (A o).indicator (G v o)) x = _
      rw [sum_indicator_eq_of_mem s hAd (G v) (hsome z hz) hx]
      simp only [G, Option.elim_some, dif_pos hz]
  -- `Lᵖ` estimates
  have hFm : ∀ v, ∀ o ∈ s, AEStronglyMeasurable (F v o) (volume.restrict (A o)) := by
    rintro v (_ | z) ho
    · exact v.memLp.1.mono_measure (Measure.restrict_mono hRO le_rfl)
    · have hz := Finset.some_mem_insertNone.1 ho
      simp only [F, Option.elim_some, dif_pos hz]
      exact (Q z (vz v z hz)).memLp.1
  have hGm : ∀ v, ∀ o ∈ s, AEStronglyMeasurable (G v o) (volume.restrict (A o)) := by
    rintro v (_ | z) ho
    · exact v.memLp_grad.1.mono_measure (Measure.restrict_mono hRO le_rfl)
    · have hz := Finset.some_mem_insertNone.1 ho
      simp only [G, Option.elim_some, dif_pos hz]
      exact (Q z (vz v z hz)).memLp_grad.1
  have hFb : ∀ v, ∀ o ∈ s, eLpNorm (F v o) p (volume.restrict (A o)) ≤
      C * eLpNorm v.toFun p (volume.restrict (B o)) := by
    rintro v (_ | z) ho
    · exact le_mul_of_one_le_left zero_le (by exact_mod_cast hC)
    · have hz := Finset.some_mem_insertNone.1 ho
      simp only [F, Option.elim_some, dif_pos hz]
      exact (hQ z hz).bound _
  have hGb : ∀ v, ∀ o ∈ s, eLpNorm (G v o) p (volume.restrict (A o)) ≤
      C * eLpNorm v.grad p (volume.restrict (B o)) := by
    rintro v (_ | z) ho
    · exact le_mul_of_one_le_left zero_le (by exact_mod_cast hC)
    · have hz := Finset.some_mem_insertNone.1 ho
      simp only [G, Option.elim_some, dif_pos hz]
      exact (hQ z hz).bound_grad _
  have hub : ∀ v, eLpNorm (u v) p volume ≤ C * eLpNorm v.toFun p (volume.restrict Oε) :=
    fun v => eLpNorm_sum_indicator_le hp0 hp s hAm hBm hAd hBd hBO (F v) v.toFun (hFm v) C (hFb v)
  have hgb : ∀ v, eLpNorm (g v) p volume ≤ C * eLpNorm v.grad p (volume.restrict Oε) :=
    fun v => eLpNorm_sum_indicator_le hp0 hp s hAm hBm hAd hBd hBO (G v) v.grad (hGm v) C (hGb v)
  have huL : ∀ v, MemLp (u v) p volume := fun v =>
    ⟨aestronglyMeasurable_sum_indicator s hAm (F v) (hFm v) volume le_rfl,
      (hub v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top v.memLp.2)⟩
  have hgL : ∀ v, MemLp (g v) p volume := fun v =>
    ⟨aestronglyMeasurable_sum_indicator s hAm (G v) (hGm v) volume le_rfl,
      (hgb v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top v.memLp_grad.2)⟩
  -- `u = v` and `g = ∇v` a.e. on `O_ε`
  have hOεcases : ∀ x ∈ Oε, x ∈ R ∨ ∃ z ∈ Z, x ∈ Cc z \ K z := by
    intro x hx
    by_cases h : ∃ z ∈ Z, x ∈ Cc z
    · obtain ⟨z, hz, hxC⟩ := h
      refine Or.inr ⟨z, hz, hxC, fun hxK => hx.2 (mem_biUnion hz hxK)⟩
    · push Not at h
      exact Or.inl ⟨hx.1, by simpa using h⟩
  have hueq : ∀ v, u v =ᵐ[volume.restrict Oε] v.toFun := by
    intro v
    have hz : ∀ z ∈ Z, ∀ᵐ x, ∀ hz : z ∈ Z, x ∈ Cc z \ K z → (Q z (vz v z hz)).toFun x = v.toFun x := by
      intro z hz
      have h1 := (ae_restrict_iff' ((hCo z hz).measurableSet.diff (hKm z hz))).1
        ((hQ z hz).eq_on (vz v z hz))
      filter_upwards [h1] with x hx _
      exact hx
    rw [EventuallyEq, ae_restrict_iff' hOεo.measurableSet]
    have hall := (eventually_all_finset Z).2 hz
    filter_upwards [hall] with x hx hxO
    rcases hOεcases x hxO with hR | ⟨z, hzZ, hxz⟩
    · exact huR v x hR
    · rw [huC v z hzZ x hxz.1]; exact hx z hzZ hzZ hxz
  have hgeq : ∀ v, g v =ᵐ[volume.restrict Oε] v.grad := by
    intro v
    have hz : ∀ z ∈ Z, ∀ᵐ x, ∀ hz : z ∈ Z, x ∈ Cc z \ K z → (Q z (vz v z hz)).grad x = v.grad x := by
      intro z hz
      have h1 := (ae_restrict_iff' ((hCo z hz).measurableSet.diff (hKm z hz))).1
        ((hQ z hz).grad_ae_eq ((hCo z hz).sdiff (hKc z hz).isClosed)
          (hOb.subset ((sdiff_subset).trans (hCO z hz))) sdiff_subset (vz v z hz))
      filter_upwards [h1] with x hx _
      exact hx
    rw [EventuallyEq, ae_restrict_iff' hOεo.measurableSet]
    have hall := (eventually_all_finset Z).2 hz
    filter_upwards [hall] with x hx hxO
    rcases hOεcases x hxO with hR | ⟨z, hzZ, hxz⟩
    · exact hgR v x hR
    · rw [hgC v z hzZ x hxz.1]; exact hx z hzZ hzZ hxz
  -- the weak gradient on `O`, by gluing
  have hbump : ∀ z ∈ Z, ∃ θ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Cc z ∧ ∀ x ∈ K z, θ =ᶠ[𝓝 x] fun _ => 1 := fun z hz =>
    exists_bump_of_compact (hKc z hz) (hCo z hz) (hKC z hz)
  let θ : ι → Sp N → ℝ := fun z => if hz : z ∈ Z then (hbump z hz).choose else 0
  have hθ : ∀ z (hz : z ∈ Z), θ z = (hbump z hz).choose := fun z hz => by simp only [θ, dif_pos hz]
  have hweak : ∀ v, HasWeakGrad O (u v) (g v) := by
    intro v
    refine hasWeakGrad_glue Z (C := Cc) (K := K) (θ := θ) (V := Oε)
      (fun z hz => hθ z hz ▸ (hbump z hz).choose_spec.1)
      (fun z hz => hθ z hz ▸ (hbump z hz).choose_spec.2.1)
      (fun z hz => hθ z hz ▸ (hbump z hz).choose_spec.2.2.1)
      (fun z hz => hθ z hz ▸ (hbump z hz).choose_spec.2.2.2)
      (fun z hz z' hz' h => hCd hz hz' h) hCO subset_rfl
      (HasWeakGrad.congr_ae_on hOεo.measurableSet v.weak (hueq v).symm (hgeq v).symm)
      (fun z hz => HasWeakGrad.congr_ae_on (hCo z hz).measurableSet (Q z (vz v z hz)).weak
        ((ae_restrict_iff' (hCo z hz).measurableSet).2
          (Eventually.of_forall fun x hx => (huC v z hz x hx).symm))
        ((ae_restrict_iff' (hCo z hz).measurableSet).2
          (Eventually.of_forall fun x hx => (hgC v z hz x hx).symm)))
      (MemLp.integrableOn_compact hp1 ((huL v).restrict O))
      (MemLp.integrableOn_compact hp1 ((hgL v).restrict O))
  -- the operator
  let P : W1p N m p Oε → W1p N m p O := fun v =>
    { toFun := u v, grad := g v, memLp := (huL v).restrict O, memLp_grad := (hgL v).restrict O,
      weak := hweak v }
  refine ⟨P, ⟨fun v => hueq v, fun v => ?_, fun v => ?_⟩, ?_, ?_⟩
  · exact (eLpNorm_restrict_le _ _ _ _).trans (hub v)
  · exact (eLpNorm_restrict_le _ _ _ _).trans (hgb v)
  · intro v z hz h0
    have hn : eLpNorm (vz v z hz).toFun p (volume.restrict (Cc z \ K z)) = 0 :=
      (eLpNorm_congr_ae h0).trans eLpNorm_zero
    have hQ0 : eLpNorm (Q z (vz v z hz)).toFun p (volume.restrict (Cc z)) = 0 :=
      le_antisymm (((hQ z hz).bound _).trans (by rw [hn, mul_zero])) zero_le
    have hQae := (eLpNorm_eq_zero_iff (Q z (vz v z hz)).memLp.1 hp0).1 hQ0
    rw [EventuallyEq, ae_restrict_iff' (hCo z hz).measurableSet] at hQae ⊢
    filter_upwards [hQae] with x hx hxC
    change u v x = 0
    rw [huC v z hz x hxC]; exact hx hxC
  · intro v x hxO hx
    exact huR v x ⟨hxO, by simpa using hx⟩

end StochHomog
