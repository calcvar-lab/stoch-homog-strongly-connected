import StochHomog.RandomPerforation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Dynamical systems, invariant sets and the subadditive ergodic theorem

* `DynSystem P N`: a (discrete) group `(T_z)_{z∈ℤᴺ}` of `ℙ`-preserving transformations
  (measurability, group property, mass invariance), §1 (notation);
* `invSigma S`: the `σ`-algebra `𝓘 = {A ∈ 𝓕 : ℙ(T_z⁻¹A Δ A) = 0 ∀ z}` of invariant sets
  (the paper writes `T_z A`; since `T_z` is a bijection with inverse `T_{-z}`, this is the same
  class);
* `IsSubadditiveProcess`: Definition A.10 (`Def-Subadditive-Process`);
* `CitedSubadditiveErgodic`: the subadditive ergodic theorem (Theorem `AK-Subadd-Theorem`,
  [Akcoglu–Krengel], [Licht–Michaille]), a **cited result**.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A (discrete) dynamical system `(Ω, 𝓕, ℙ, {T_z}_{z∈ℤᴺ})`. -/
structure DynSystem (P : Measure Ω) (N : ℕ) extends ZAction Ω N where
  /-- `T_0 = id`. -/
  T_zero : ∀ ω, T 0 ω = ω
  /-- Measurability and mass invariance: `T_z` is measurable and `ℙ ∘ T_z⁻¹ = ℙ`. -/
  preserving : ∀ z, MeasurePreserving (T z) P P

namespace DynSystem

variable {P : Measure Ω} (S : DynSystem P N)

theorem T_neg (z : Fin N → ℤ) (ω : Ω) : S.T (-z) (S.T z ω) = ω := by
  rw [S.T_add, neg_add_cancel, S.T_zero]

theorem measurable_T (z : Fin N → ℤ) : Measurable (S.T z) := (S.preserving z).measurable

/-- A set `A ∈ 𝓕` is invariant if `ℙ(T_z⁻¹A Δ A) = 0` for all `z ∈ ℤᴺ`. -/
def IsInvariant (A : Set Ω) : Prop :=
  MeasurableSet A ∧ ∀ z, P (symmDiff (S.T z ⁻¹' A) A) = 0

/-- The `σ`-algebra `𝓘` of invariant sets. -/
def invSigma : MeasurableSpace Ω where
  MeasurableSet' A := S.IsInvariant A
  measurableSet_empty := ⟨MeasurableSet.empty, fun z => by simp⟩
  measurableSet_compl A hA := ⟨hA.1.compl, fun z => by
    rw [preimage_compl, compl_symmDiff_compl]; exact hA.2 z⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun n => (hf n).1, fun z => by
    rw [preimage_iUnion]
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null fun n => (hf n).2 z)
    rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, Or.inl ⟨hn, fun h => h2 (mem_iUnion.2 ⟨n, h⟩)⟩⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, Or.inr ⟨hn, fun h => h2 (mem_iUnion.2 ⟨n, h⟩)⟩⟩⟩

theorem invSigma_le : S.invSigma ≤ mΩ := fun _ hA => hA.1

/-- The dynamical system is ergodic if `ℙ(A) ∈ {0,1}` for all `A ∈ 𝓘`. -/
def IsErgodic : Prop := ∀ A, S.IsInvariant A → P A = 0 ∨ P A = 1

theorem T_neg' (z : Fin N → ℤ) (ω : Ω) : S.T z (S.T (-z) ω) = ω := by
  rw [S.T_add, add_neg_cancel, S.T_zero]

/-- `T_z` as a measurable equivalence (inverse `T_{-z}`). -/
def equivT (z : Fin N → ℤ) : Ω ≃ᵐ Ω where
  toFun := S.T z
  invFun := S.T (-z)
  left_inv ω := S.T_neg z ω
  right_inv ω := S.T_neg' z ω
  measurable_toFun := S.measurable_T z
  measurable_invFun := S.measurable_T (-z)

/-- `𝔼^𝓘(X ∘ T_z) = 𝔼^𝓘(X)`, eq. (3.21) (`Proof-Lemma-Random-Grid-EquAT1-bis`). -/
theorem condExp_comp_T [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (z : Fin N → ℤ) : P[X ∘ S.T z | S.invSigma] =ᵐ[P] P[X | S.invSigma] := by
  have hpres := S.preserving z
  have hemb : MeasurableEmbedding (S.T z) := (S.equivT z).measurableEmbedding
  have hXT : Integrable (X ∘ S.T z) P := (hpres.integrable_comp_emb hemb).2 hX
  refine (ae_eq_condExp_of_forall_setIntegral_eq S.invSigma_le hXT
    (fun A _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp S.invSigma_le hX hA]
  have hAeq : (S.T z ⁻¹' A : Set Ω) =ᵐ[P] A := by
    rw [ae_eq_set]
    have h := hA.2 z
    rw [symmDiff_def] at h
    exact ⟨measure_mono_null subset_union_left h, measure_mono_null subset_union_right h⟩
  exact (hpres.setIntegral_preimage_emb hemb X A).symm.trans (setIntegral_congr_set hAeq)

end DynSystem

/-- `]0,k[ᴺ`. -/
def cubeK (k : ℝ) : Set (Sp N) := cube k (fun _ => k / 2)

/-- **Definition A.10** (`Def-Subadditive-Process`): `𝒮 : 𝒪_b(ℝᴺ) → L¹_ℙ(Ω)` is a subadditive
process (subadditivity, covariance, boundedness).

**Choice (deviation from the literal text).** The paper takes `𝒮` with values in `L¹_ℙ(Ω)`, i.e.
the three conditions hold `ℙ`-a.e. *for each* set. Theorem `AK-Subadd-Theorem` then asserts a
limit for the uncountably many cubes `ε⁻¹Q` outside one null set `Ω′` independent of `Q`, which is
meaningless (and false: modify a good process at the single point `ω = frac(side Q)` for each
cube `Q`). Here the three conditions hold on **one** set of full probability, for all sets at once.
This is what the two processes of the paper satisfy (`𝒮_E` everywhere, `𝒮^ξ` on the set given by
(I₀) and (I₂)). -/
structure IsSubadditiveProcess {P : Measure Ω} (S : DynSystem P N)
    (𝒮 : Set (Sp N) → Ω → ℝ) : Prop where
  integrable : ∀ A, IsOpen A → Bornology.IsBounded A → Integrable (𝒮 A) P
  subadd : ∀ᵐ ω ∂P, ∀ A B C : Set (Sp N), IsOpen A → Bornology.IsBounded A → IsOpen B →
    IsOpen C → B ⊆ A → C ⊆ A → Disjoint B C → volume (A \ (B ∪ C)) = 0 →
    𝒮 A ω ≤ 𝒮 B ω + 𝒮 C ω
  covariant : ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A → Bornology.IsBounded A →
    ∀ z : Fin N → ℤ, 𝒮 ((fun x => x + zcast z) '' A) ω = 𝒮 A (S.T z ω)
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ A : Set (Sp N), IsOpen A →
    Bornology.IsBounded A → 0 ≤ 𝒮 A ω ∧ 𝒮 A ω ≤ C * volume.real A

/-- **Cited result: the subadditive ergodic theorem** (Theorem `AK-Subadd-Theorem`,
[Akcoglu–Krengel 1981], [Licht–Michaille 2002]): for a subadditive process `𝒮`, there is a set of
full probability, independent of `Q`, on which for every open cube `Q`
`lim_{ε→0} 𝒮(ε⁻¹Q)/𝓛ᴺ(ε⁻¹Q) = inf_{k∈ℕ*} 𝔼^𝓘(𝒮(]0,k[ᴺ))/kᴺ`. -/
def CitedSubadditiveErgodic.{u} (N : ℕ) : Prop :=
  ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : DynSystem P N) (𝒮 : Set (Sp N) → Ω → ℝ), IsSubadditiveProcess S 𝒮 →
    ∀ᵐ ω ∂P, ∀ (ρ : ℝ) (x : Sp N), 0 < ρ →
      Tendsto (fun ε => 𝒮 (cube (ρ / ε) (ε⁻¹ • x)) ω / volume.real (cube (ρ / ε) (ε⁻¹ • x)))
        (𝓝[>] 0)
        (𝓝 (⨅ k : ℕ, (P[𝒮 (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω / ((k : ℝ) + 1) ^ N))

end StochHomog
