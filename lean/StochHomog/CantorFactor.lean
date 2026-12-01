import Mathlib

/-!
# Factorization of a jointly measurable function through Cantor space

`exists_factor_cantor`: a measurable `W : Ω × Z → [0,∞]` factors as `W(ω,z) = W'(ψ ω, z)` with
`ψ : Ω → (ℕ → Bool)` measurable and `W'` measurable. Every measurable set of `Ω × Z` is measurable
for `σ(𝒜) ⊗ 𝓩` for a countable family `𝒜` of measurable sets of `Ω`
(`exists_countable_of_measurableSet_prod`), and `σ(W)` is countably generated.
-/

open MeasureTheory Set MeasurableSpace
open scoped ENNReal

namespace StochHomog

theorem prod_mono_left {Ω Z : Type*} {m₁ m₂ : MeasurableSpace Ω} (mZ : MeasurableSpace Z)
    (h : m₁ ≤ m₂) : m₁.prod mZ ≤ m₂.prod mZ :=
  sup_le_sup_right (comap_mono h) _

/-- **Countable generation of the sections**: a measurable set of `Ω × Z` is measurable for
`σ(𝒜) ⊗ 𝓩` with `𝒜` a countable family of measurable subsets of `Ω`. -/
theorem exists_countable_of_measurableSet_prod {Ω Z : Type*} [mΩ : MeasurableSpace Ω]
    [mZ : MeasurableSpace Z] {E : Set (Ω × Z)} (hE : MeasurableSet E) :
    ∃ 𝒜 : Set (Set Ω), 𝒜.Countable ∧ (∀ A ∈ 𝒜, MeasurableSet A) ∧
      MeasurableSet[(generateFrom 𝒜).prod mZ] E := by
  refine induction_on_inter (C := fun E _ => ∃ 𝒜 : Set (Set Ω), 𝒜.Countable ∧
      (∀ A ∈ 𝒜, MeasurableSet A) ∧ MeasurableSet[(generateFrom 𝒜).prod mZ] E)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · exact ⟨∅, countable_empty, fun _ h => h.elim, @MeasurableSet.empty _ ((generateFrom ∅).prod mZ)⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    refine ⟨{A}, countable_singleton A, fun A' h => (mem_singleton_iff.1 h) ▸ hA, ?_⟩
    exact @MeasurableSet.prod _ _ (generateFrom {A}) mZ _ _
      (measurableSet_generateFrom (mem_singleton A)) hB
  · rintro t - ⟨𝒜, h1, h2, h3⟩
    exact ⟨𝒜, h1, h2, h3.compl⟩
  · rintro f - - hf
    choose 𝒜 h1 h2 h3 using hf
    refine ⟨⋃ i, 𝒜 i, countable_iUnion h1, fun A hA => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hA; exact h2 i A hi
    · refine @MeasurableSet.iUnion _ _ ((generateFrom (⋃ i, 𝒜 i)).prod mZ) _ _ fun i => ?_
      exact prod_mono_left mZ (generateFrom_mono (subset_iUnion 𝒜 i)) _ (h3 i)

open scoped Classical in
/-- **Factorization through Cantor space** of a jointly measurable function. -/
theorem exists_factor_cantor {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {W : Ω × Z → ℝ≥0∞} (hW : Measurable W) :
    ∃ ψ : Ω → (ℕ → Bool), Measurable ψ ∧ ∃ W' : (ℕ → Bool) × Z → ℝ≥0∞, Measurable W' ∧
      ∀ q, W q = W' (ψ q.1, q.2) := by
  set g := countableGeneratingSet ℝ≥0∞
  have hg : ∀ u ∈ g, ∃ 𝒜 : Set (Set Ω), 𝒜.Countable ∧ (∀ A ∈ 𝒜, MeasurableSet A) ∧
      MeasurableSet[(generateFrom 𝒜).prod mZ] (W ⁻¹' u) := fun u hu =>
    exists_countable_of_measurableSet_prod (hW (measurableSet_countableGeneratingSet hu))
  choose! 𝒜 h𝒜c h𝒜m h𝒜 using hg
  set 𝒜' : Set (Set Ω) := insert ∅ (⋃ u ∈ g, 𝒜 u)
  have h𝒜'c : 𝒜'.Countable :=
    (countable_countableGeneratingSet.biUnion fun u hu => h𝒜c u hu).insert ∅
  obtain ⟨e, he⟩ := h𝒜'c.exists_eq_range (insert_nonempty _ _)
  have hem : ∀ i, MeasurableSet (e i) := by
    intro i
    have : e i ∈ 𝒜' := he ▸ mem_range_self i
    rcases this with h | h
    · rw [h]; exact MeasurableSet.empty
    · obtain ⟨u, hu, hA⟩ := mem_iUnion₂.1 h; exact h𝒜m u hu _ hA
  set ψ : Ω → (ℕ → Bool) := fun ω i => decide (ω ∈ e i)
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun i => measurable_to_countable' fun b => ?_
    cases b
    · have : (fun ω => ψ ω i) ⁻¹' {false} = (e i)ᶜ := by ext ω; simp [ψ]
      rw [this]; exact (hem i).compl
    · have : (fun ω => ψ ω i) ⁻¹' {true} = e i := by ext ω; simp [ψ]
      rw [this]; exact hem i
  refine ⟨ψ, hψ, ?_⟩
  -- `W` is measurable for the pullback of the product σ-algebra along `ψ × id`
  set F : Ω × Z → (ℕ → Bool) × Z := fun q => (ψ q.1, q.2)
  have hgen : generateFrom 𝒜' ≤ MeasurableSpace.comap ψ inferInstance := by
    refine generateFrom_le fun A hA => ?_
    have hA' : A ∈ range e := he ▸ hA
    obtain ⟨i, rfl⟩ := hA'
    refine ⟨{c | c i = true}, measurableSet_eq_fun (measurable_pi_apply i) measurable_const, ?_⟩
    ext ω; simp [ψ]
  have hle : (generateFrom 𝒜').prod mZ ≤ MeasurableSpace.comap F inferInstance := by
    rw [show (inferInstance : MeasurableSpace ((ℕ → Bool) × Z)) =
      (inferInstance : MeasurableSpace (ℕ → Bool)).prod mZ from rfl]
    simp only [MeasurableSpace.prod, comap_sup, comap_comp]
    refine sup_le_sup ?_ le_rfl
    calc MeasurableSpace.comap Prod.fst (generateFrom 𝒜') ≤ MeasurableSpace.comap Prod.fst (MeasurableSpace.comap ψ inferInstance) :=
          comap_mono hgen
      _ = MeasurableSpace.comap (Prod.fst ∘ F) inferInstance := by rw [comap_comp]; rfl
  have hWm : Measurable[MeasurableSpace.comap F inferInstance] W := by
    intro s hs
    have : MeasurableSet[MeasurableSpace.comap W inferInstance] (W ⁻¹' s) := ⟨s, hs, rfl⟩
    rw [← generateFrom_countableGeneratingSet (α := ℝ≥0∞), comap_generateFrom] at this
    refine hle _ ?_
    refine generateFrom_le ?_ _ this
    rintro _ ⟨u, hu, rfl⟩
    refine prod_mono_left mZ (generateFrom_mono ?_) _ (h𝒜 u hu)
    exact fun A hA => Or.inr (mem_iUnion₂.2 ⟨u, hu, hA⟩)
  obtain ⟨W', hW'm, hW'⟩ := hWm.exists_eq_measurable_comp
  exact ⟨W', hW'm, fun q => congrFun hW' q⟩

end StochHomog
