import StochHomog.Lemma314
import StochHomog.LipschitzNull

/-!
# Hypothesis (H₀) and Remark 3.9 (a), (c)

(H₀) at `ω`: there are an open `H₀ ⊆ ]0,1[ᴺ` with Lipschitz boundary, `cl H₀ ∩ ∂]0,1[ᴺ = ∅`,
`]0,1[ᴺ ∖ cl H₀` connected, and `L ≥ 1` such that for every `z ∈ ℤᴺ` there is a bijection `Φ_z` of
`[0,1]ᴺ` onto itself, mapping `∂]0,1[ᴺ` onto itself and `H(T_z ω)` onto `H₀`, with
`L⁻¹|x - y| ≤ |Φ_z(x) - Φ_z(y)| ≤ L|x - y|` on `[0,1]ᴺ` (footnote of (H₀)).

Remark 3.9: (a) `cl H(T_z ω) ⊆ ]0,1[ᴺ`; (c) `|∂H(T_z ω)| = 0`.
(Distances are those of the sup norm of `ℝᴺ`; since `L` is existential, this is equivalent.)
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `Φ` is `L`-bi-Lipschitz on `K`. -/
def BiLipOn (Φ : Sp N → Sp N) (K : Set (Sp N)) (L : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ L * dist (Φ x) (Φ y) ∧ dist (Φ x) (Φ y) ≤ L * dist x y

/-- **Hypothesis (H₀)** at `ω`. -/
def HypH0 [NeZero N] (S : DynSystem P N) (H : Ω → Set (Sp N)) (ω : Ω) : Prop :=
  ∃ H₀ : Set (Sp N), IsOpen H₀ ∧ H₀ ⊆ cubeK 1 ∧ HasLipschitzBoundary H₀ ∧
    Disjoint (closure H₀) (frontier (cubeK (N := N) 1)) ∧ IsConnected (cubeK 1 \ closure H₀) ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z : Fin N → ℤ, ∃ Φ : Sp N → Sp N,
      BijOn Φ (closure (cubeK 1)) (closure (cubeK 1)) ∧
      Φ '' frontier (cubeK 1) = frontier (cubeK 1) ∧ Φ '' H (S.T z ω) = H₀ ∧
      BiLipOn Φ (closure (cubeK 1)) L

theorem Ycell_subset_closure_cubeK : (Ycell : Set (Sp N)) ⊆ closure (cubeK 1) := by
  intro y hy
  rw [cubeK, closure_cube (by norm_num : (0 : ℝ) < 1)]
  intro i _
  simp only [mem_Icc]
  constructor <;> linarith [(hy i).1, (hy i).2]

section Remark

variable [NeZero N] {Φ : Sp N → Sp N} {L : ℝ} {A H₀ : Set (Sp N)}

private theorem lip_of_biLip (hL : 1 ≤ L) (hΦ : BiLipOn Φ (closure (cubeK (N := N) 1)) L) :
    LipschitzOnWith (Real.toNNReal L) Φ (closure (cubeK 1)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by linarith)]
  exact (hΦ x hx y hy).2

/-- The core of Remark 3.9: under the assumptions on `Φ`, `A` is open, `cl A ⊆ ]0,1[ᴺ` and
`Φ(∂A) ⊆ ∂H₀`. -/
theorem remark39_core (hH₀o : IsOpen H₀) (hH₀Y : H₀ ⊆ cubeK 1)
    (hdisj : Disjoint (closure H₀) (frontier (cubeK (N := N) 1))) (hL : 1 ≤ L)
    (hbij : BijOn Φ (closure (cubeK 1)) (closure (cubeK 1)))
    (hfr : Φ '' frontier (cubeK 1) = frontier (cubeK 1)) (hA : Φ '' A = H₀)
    (hAK : A ⊆ closure (cubeK 1)) (hΦ : BiLipOn Φ (closure (cubeK 1)) L) :
    IsOpen A ∧ closure A ⊆ cubeK 1 ∧ Φ '' frontier A ⊆ frontier H₀ := by
  set K := closure (cubeK (N := N) 1)
  have hYo : IsOpen (cubeK (N := N) 1) := isOpen_cube _ _
  have hfrK : frontier (cubeK (N := N) 1) = K \ cubeK 1 := hYo.frontier_eq
  have hcont : ContinuousOn Φ K := (lip_of_biLip hL hΦ).continuousOn
  have hAcl : closure A ⊆ K := closure_minimal hAK isClosed_closure
  -- `Φ(cl A) ⊆ cl H₀`
  have himcl : Φ '' closure A ⊆ closure H₀ := by
    rw [← hA]; exact (hcont.mono hAcl).image_closure
  -- (a): `cl A ⊆ ]0,1[ᴺ`
  have ha : closure A ⊆ cubeK 1 := by
    intro x hx
    by_contra hxY
    have hxfr : x ∈ frontier (cubeK (N := N) 1) := by rw [hfrK]; exact ⟨hAcl hx, hxY⟩
    have h1 : Φ x ∈ frontier (cubeK (N := N) 1) := hfr ▸ mem_image_of_mem Φ hxfr
    exact Set.disjoint_left.1 hdisj (himcl (mem_image_of_mem Φ hx)) h1
  -- `A = {x ∈ ]0,1[ᴺ : Φ x ∈ H₀}`, hence open
  have hAeq : A = cubeK 1 ∩ Φ ⁻¹' H₀ := by
    ext x
    constructor
    · intro hx
      exact ⟨ha (subset_closure hx), hA ▸ mem_image_of_mem Φ hx⟩
    · rintro ⟨hxY, hxH⟩
      rw [← hA] at hxH
      obtain ⟨a, haA, hax⟩ := hxH
      rw [← hbij.injOn (hAK haA) (subset_closure hxY) hax]; exact haA
  have hAo : IsOpen A := by
    rw [hAeq]
    exact (hcont.mono subset_closure).isOpen_inter_preimage hYo hH₀o
  refine ⟨hAo, ha, ?_⟩
  -- `Φ(∂A) ⊆ ∂H₀`
  rintro _ ⟨x, hx, rfl⟩
  rw [hAo.frontier_eq] at hx
  rw [hH₀o.frontier_eq]
  refine ⟨himcl (mem_image_of_mem Φ hx.1), fun hxH => hx.2 ?_⟩
  rw [hAeq]; exact ⟨ha hx.1, hxH⟩

/-- `|∂A| = 0` (Remark 3.9 (c)), from `Φ(∂A) ⊆ ∂H₀`, `|∂H₀| = 0` and the Lipschitz continuity of
`Φ⁻¹`. -/
theorem remark39_null (hL : 1 ≤ L) (hbij : BijOn Φ (closure (cubeK (N := N) 1)) (closure (cubeK 1)))
    (hΦ : BiLipOn Φ (closure (cubeK 1)) L) (hAK : closure A ⊆ closure (cubeK 1))
    (hfrA : Φ '' frontier A ⊆ frontier H₀) (hH₀ : volume (frontier H₀) = 0) :
    volume (frontier A) = 0 := by
  set K := closure (cubeK (N := N) 1)
  set Ψ := Function.invFunOn Φ K
  have hleft : LeftInvOn Ψ Φ K := hbij.injOn.leftInvOn_invFunOn
  have hfrK : frontier A ⊆ K := frontier_subset_closure.trans hAK
  have hΨ : LipschitzOnWith (Real.toNNReal L) Ψ (Φ '' K) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hleft hx, hleft hy, Real.coe_toNNReal _ (by linarith)]
    exact (hΦ x hx y hy).1
  have himg : frontier A = Ψ '' (Φ '' frontier A) := (hleft.mono hfrK).image_image.symm
  have hd : (0 : ℝ) ≤ Fintype.card (Fin N) := by positivity
  have h1 : μH[Fintype.card (Fin N)] (Ψ '' (Φ '' frontier A)) ≤
      (Real.toNNReal L : ℝ≥0∞) ^ (Fintype.card (Fin N) : ℝ) *
        μH[Fintype.card (Fin N)] (Φ '' frontier A) :=
    (hΨ.mono (image_mono hfrK)).hausdorffMeasure_image_le hd
  have h2 : μH[Fintype.card (Fin N)] (Φ '' frontier A) = 0 := by
    rw [hausdorffMeasure_pi_real]
    exact measure_mono_null hfrA hH₀
  rw [himg, ← hausdorffMeasure_pi_real (ι := Fin N)]
  exact le_antisymm (h1.trans (by rw [h2, mul_zero])) zero_le

/-- **Remark 3.9 (a), (c)**: under (H₀) at `ω` (and `H(·) ⊆ [0,1[ᴺ`), for all `z ∈ ℤᴺ`,
`cl H(T_z ω) ⊆ ]0,1[ᴺ` and `|∂H(T_z ω)| = 0`. -/
theorem remark39 (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell) {ω : Ω}
    (hH0 : HypH0 S H ω) (z : Fin N → ℤ) :
    closure (H (S.T z ω)) ⊆ cubeK 1 ∧ volume (frontier (H (S.T z ω))) = 0 := by
  obtain ⟨H₀, hH₀o, hH₀Y, hH₀L, hdisj, -, L, hL, hΦz⟩ := hH0
  obtain ⟨Φ, hbij, hfr, hA, hΦ⟩ := hΦz z
  have hAK : H (S.T z ω) ⊆ closure (cubeK 1) := (hHY _).trans Ycell_subset_closure_cubeK
  obtain ⟨-, ha, hfrA⟩ := remark39_core hH₀o hH₀Y hdisj hL hbij hfr hA hAK hΦ
  exact ⟨ha, remark39_null hL hbij hΦ (ha.trans subset_closure) hfrA
    (volume_frontier_null_of_lipschitz hH₀L)⟩

end Remark

/-- **Lemma 3.15** (`Lemma-Random-Grid`), **condition (C₁)**, under (H₀) (a.s.) and (H₁): for
`ℙ`-a.e. `ω`, `𝟙_{O_ε(ω)} ⇀* ϱ(ω)` in `L^∞(O)`, where
`ϱ = 𝔼^𝓘[𝓛ᴺ(]0,1[ᴺ ∩ E(·))] = 1 - 𝔼^𝓘[𝓛ᴺ(H(·))]` a.e. and `ϱ ∈ ]0,1]`. -/
theorem lemma314_C1_of_H0 [NeZero N] (hAK : CitedSubadditiveErgodic.{u} N)
    [IsProbabilityMeasure P] (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) :
    (∀ᵐ ω ∂P, HasDensity O (Oeps O S.toZAction H ω) ((P[SE S H (cubeK 1) | S.invSigma]) ω)) ∧
      P[SE S H (cubeK 1) | S.invSigma] =ᵐ[P]
        fun ω => 1 - (P[fun ω => volume.real (H ω) | S.invSigma]) ω := by
  have ha : ∀ᵐ ω ∂P, ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1 :=
    hH0.mono fun ω h z => (remark39 S hHY h z).1
  have hc : ∀ᵐ ω ∂P, volume (frontier (H ω)) = 0 :=
    hH0.mono fun ω h => by have := (remark39 S hHY h 0).2; rwa [S.T_zero] at this
  exact ⟨lemma314_C1 hAK S hHY hH1 ha hOo hOb, condExp_SE_eq S hH1 ha hc⟩

end StochHomog
