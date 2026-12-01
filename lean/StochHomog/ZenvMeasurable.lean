import StochHomog.LipParam
import StochHomog.AnalyticNull
import StochHomog.CantorFactor

/-!
# Measurability of `(ω, x) ↦ 𝒵W(ω, x, ξ)` (the `\todo` of Theorem 3.19)

For `W` a random integrand (jointly measurable in `(ω, x, ξ)`) and every `ξ`, the section
`(ω, x) ↦ 𝒵W(ω, x, ξ)` is a.e.-measurable for `P ⊗ 𝓛ᴺ` (`aemeasurable_Zenv_section`):

* `W` factors through Cantor space: `W(ω,x,ζ) = W'(ψ ω, x, ζ)` (`exists_factor_cantor`);
* `𝒵W'(c,x,ξ) = inf_θ J(c,x,θ)` over the Polish space `LipParam` (`Zenv_eq_iInf_lipParam`), with
  `J` Borel (measurability of the derivative with parameters);
* `{𝒵W' < t}` is the projection of a Borel set of a Polish space, hence analytic, hence
  null-measurable for every s-finite measure (`AnalyticSet.nullMeasurableSet'`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

noncomputable instance : MeasurableSpace (L1 N m) := borel _
instance : BorelSpace (L1 N m) := ⟨rfl⟩

theorem measurable_fderiv_lipDecode :
    Measurable fun p : LipParam N m × Sp N => fderiv ℝ (lipDecode p.1) p.2 :=
  measurable_fderiv_with_param ℝ continuous_lipDecode

/-- **Null-measurability of the sections of `𝒵W'`** for `W'` Borel on Cantor space. -/
theorem aemeasurable_Zenv_section_of_factor [NeZero N]
    (W' : (ℕ → Bool) × (Sp N × Mat m N) → ℝ≥0∞) (hW' : Measurable W') (ξ : Mat m N)
    (ν : Measure ((ℕ → Bool) × Sp N)) [SFinite ν] :
    AEMeasurable (fun p : (ℕ → Bool) × Sp N => Zenv (fun x ζ => W' (p.1, (x, ζ))) p.2 ξ) ν := by
  set J : ((ℕ → Bool) × Sp N) × LipParam N m → ℝ≥0∞ := fun q =>
    ∫⁻ y in Ycube, W' (q.1.1, (q.1.2, ξ + fderiv ℝ (lipDecode q.2) y))
  have hJ : Measurable J := by
    have hf : Measurable fun r : (((ℕ → Bool) × Sp N) × LipParam N m) × Sp N =>
        W' (r.1.1.1, (r.1.1.2, ξ + fderiv ℝ (lipDecode r.1.2) r.2)) := by
      refine hW'.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.add (measurable_fderiv_lipDecode.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
    exact hf.lintegral_prod_right'
  set Z : (ℕ → Bool) × Sp N → ℝ≥0∞ := fun p => Zenv (fun x ζ => W' (p.1, (x, ζ))) p.2 ξ
  have hZ : ∀ p, Z p = ⨅ θ : LipParam N m, J (p, θ) := fun p => Zenv_eq_iInf_lipParam _ _ _
  have hsub : ∀ t : ℝ≥0∞, Z ⁻¹' Iio t = Prod.fst '' {q | J q < t} := by
    intro t
    ext p
    simp only [mem_preimage, mem_Iio, hZ, iInf_lt_iff, mem_image, mem_setOf_eq, Prod.exists,
      exists_and_right, exists_eq_right]
  have hnull : ∀ t : ℝ≥0∞, NullMeasurableSet (Z ⁻¹' Iio t) ν := by
    intro t
    rw [hsub]
    exact AnalyticSet.nullMeasurableSet'
      ((measurableSet_lt hJ measurable_const).analyticSet_image measurable_fst) ν
  have hZn : NullMeasurable Z ν := by
    show @Measurable (NullMeasurableSpace ((ℕ → Bool) × Sp N) ν) ℝ≥0∞ _ _ Z
    exact measurable_of_Iio hnull
  exact hZn.aemeasurable_of_aerange (t := univ) (Eventually.of_forall fun _ => mem_univ _)

/-- **`𝒵W(·,·,ξ)` is a.e.-measurable for `P ⊗ 𝓛ᴺ`** when `W` is a random integrand. -/
theorem aemeasurable_Zenv_section [NeZero N] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2) (ξ : Mat m N) :
    AEMeasurable (fun q : Ω × Sp N => Zenv (W q.1) q.2 ξ) (P.prod volume) := by
  obtain ⟨ψ, hψ, W', hW', hfac⟩ := exists_factor_cantor (Z := Sp N × Mat m N) hWj
  have hWeq : ∀ ω, W ω = fun x ζ => W' (ψ ω, (x, ζ)) := fun ω =>
    funext fun x => funext fun ζ => hfac (ω, (x, ζ))
  set Ψ : Ω × Sp N → (ℕ → Bool) × Sp N := fun q => (ψ q.1, q.2)
  have hΨ : Measurable Ψ := (hψ.comp measurable_fst).prodMk measurable_snd
  have h := (aemeasurable_Zenv_section_of_factor W' hW' ξ
    (Measure.map Ψ (P.prod volume))).comp_measurable hΨ
  convert h using 1
  funext q
  simp only [Function.comp_apply, Ψ, hWeq]

end StochHomog
