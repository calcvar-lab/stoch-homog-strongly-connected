import StochHomog.StrongConnectedness
import Homogenization.DensityHaff

/-!
# The density condition of Khruslov and Marchenko (Lemma 2.2)

Formalization of Lemma `Lemma-KM-density-condition` (Lemma 2.2): `(C₁^ω)` implies the lower
bound on the measure of `O_ε ∩ Q_ρ(x)` used by Khruslov and Marchenko.

The proof differs slightly from the paper: instead of the compactness of
`K_ρ = {x : Q_ρ(x) ⊂ O}` in `L¹(O)`, it uses finitely many smaller cubes `Q_r(δk)` centred on the
grid `δℤᴺ`: every cube `Q_ρ(x) ⊂ O` contains one of them, and `(C₁^ω)` is applied to each of them.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ}

theorem cube_subset_cube_of_close {ρ r δ : ℝ} {x c : Sp N} (hc : ∀ i, |x i - c i| ≤ δ / 2)
    (hrδ : r / 2 + δ / 2 ≤ ρ / 2) : cube r c ⊆ cube ρ x := by
  intro y hy i _
  have hyi := hy i (mem_univ i)
  have hci := abs_le.1 (hc i)
  simp only [mem_Ioo] at hyi ⊢
  constructor <;> linarith [hyi.1, hyi.2, hci.1, hci.2]

theorem closure_cube_subset_cube {δ r : ℝ} (hδ : 0 < δ) (hδr : δ < r) (c : Sp N) :
    closure (cube δ c) ⊆ cube r c := by
  rw [closure_cube hδ]
  intro y hy i _
  have hyi := hy i (mem_univ i)
  simp only [mem_Icc, mem_Ioo] at hyi ⊢
  constructor <;> linarith [hyi.1, hyi.2]

/-- **Lemma 2.2** (`Lemma-KM-density-condition`): under `(C₁^ω)`, for every `ρ > 0` there exists
`ε_ρ > 0` such that `𝓛ᴺ(O_ε ∩ Q_ρ(x)) ≥ ½ ϱ ρᴺ` for every `x` with `Q_ρ(x) ⊂ O` and every
`ε ∈ ]0, ε_ρ[`. -/
theorem km_density [NeZero N] {O : Set (Sp N)} (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ερ > 0, ∀ x : Sp N, cube ρ x ⊆ O → ∀ ε ∈ Ioo 0 ερ,
      1 / 2 * ϱ * ρ ^ N ≤ (volume (Oe ε ∩ cube ρ x)).toReal := by
  obtain ⟨hϱ, -, hlim⟩ := hD
  -- Step 1: choose `δ ∈ ]0, ρ/3[` with `(ρ - 2δ)ᴺ > ¾ ρᴺ`
  have hcont : ContinuousAt (fun t : ℝ => (ρ - 2 * t) ^ N) 0 := by fun_prop
  have h34 : 3 / 4 * ρ ^ N < (ρ - 2 * 0) ^ N := by
    have : 0 < ρ ^ N := pow_pos hρ N
    simp only [mul_zero, sub_zero]; linarith
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℝ, 3 / 4 * ρ ^ N < (ρ - 2 * δ) ^ N ∧ δ ∈ Ioo 0 (ρ / 3) :=
    (((hcont.eventually (lt_mem_nhds h34)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ρ / 3))).exists
  obtain ⟨hδ0, hδρ⟩ := hδ2
  set r := ρ - 2 * δ with hr
  have hr0 : 0 < r := by linarith
  have hδr : δ < r := by linarith
  -- Step 2: the finite family of grid cubes `Q_r(δk) ⊂ O`
  set c : (Fin N → ℤ) → Sp N := fun k => δ • Homogenization.zcast k with hc
  set Z : Set (Fin N → ℤ) := {k | cube r (c k) ⊆ O} with hZ
  have hZfin : Z.Finite := (finite_gridCells hδ0 hOb).subset fun k hk =>
    (closure_cube_subset_cube hδ0 hδr (c k)).trans hk
  set η := 1 / 4 * ϱ * ρ ^ N with hη
  have hηpos : 0 < η := by positivity
  have hev : ∀ k ∈ Z, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ϱ * r ^ N - η < (volume (Oe ε ∩ cube r (c k))).toReal := by
    intro k hk
    have hI : Integrable ((cube r (c k)).indicator (1 : Sp N → ℝ)) volume :=
      (integrable_indicator_iff (isOpen_cube r (c k)).measurableSet).2
        (integrableOn_const (volume_cube_ne_top r (c k)))
    have hint : IntegrableOn ((cube r (c k)).indicator (1 : Sp N → ℝ)) O := hI.integrableOn
    have hlimk := hlim _ hint
    have hO_eq : ∫ x in O, (cube r (c k)).indicator (1 : Sp N → ℝ) x = r ^ N := by
      rw [integral_indicator_one (isOpen_cube r (c k)).measurableSet, measureReal_def,
        Measure.restrict_apply (isOpen_cube r (c k)).measurableSet,
        inter_eq_left.2 hk, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le]
    have hOe_eq : ∀ ε, ∫ x in Oe ε, (cube r (c k)).indicator (1 : Sp N → ℝ) x =
        (volume (Oe ε ∩ cube r (c k))).toReal := by
      intro ε
      rw [integral_indicator_one (isOpen_cube r (c k)).measurableSet, measureReal_def,
        Measure.restrict_apply (isOpen_cube r (c k)).measurableSet, inter_comm]
    rw [hO_eq] at hlimk
    simp only [hOe_eq] at hlimk
    exact hlimk.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ερ, hερ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hZfin.eventually_all.2 hev)
  refine ⟨ερ, hερ, fun x hx ε hε => ?_⟩
  -- Step 3: `Q_ρ(x)` contains the grid cube `Q_r(δk)` with `k = round(x/δ)`
  set k : Fin N → ℤ := fun i => round (x i / δ) with hk
  have hclose : ∀ i, |x i - c k i| ≤ δ / 2 := by
    intro i
    have h := abs_sub_round (x i / δ)
    have : x i - c k i = δ * (x i / δ - round (x i / δ)) := by
      simp only [hc, hk, Pi.smul_apply, smul_eq_mul, Homogenization.zcast]
      field_simp
    rw [this, abs_mul, abs_of_pos hδ0]
    nlinarith
  have hQ : cube r (c k) ⊆ cube ρ x := cube_subset_cube_of_close hclose (by linarith)
  have hkZ : k ∈ Z := hQ.trans hx
  have hε' := hsub hε k hkZ
  have hmono : (volume (Oe ε ∩ cube r (c k))).toReal ≤ (volume (Oe ε ∩ cube ρ x)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (volume_cube_ne_top ρ x)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_right _ hQ))
  have hrN : 3 / 4 * ρ ^ N ≤ r ^ N := hδ1.le
  have : ϱ * (3 / 4 * ρ ^ N) ≤ ϱ * r ^ N := mul_le_mul_of_nonneg_left hrN hϱ.le
  linarith

end StochHomog
