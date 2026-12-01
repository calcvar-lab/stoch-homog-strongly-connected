import StochHomog.CitedFonseca
import StochHomog.SingularHomog

/-!
# Proof of the cited estimate (`Lipschitz-EsTiMaTe-OnZW`): `CitedZLipschitz`

If `𝒵L(x,·) ≤ β(1+|ξ|ᵖ)`, then `𝒵L(x,·)` is finite, hence rank-one convex
(Proposition `FonsecaProperties`(b), `citedFonsecaRankOne`), hence convex along each matrix
coordinate (library `RankOneConvexOn.coordConvex`), and a separately convex function with
`p`-growth satisfies `|f(ξ)-f(ζ)| ≤ L|ξ-ζ|(1+|ξ|^{p-1}+|ζ|^{p-1})` with `L` depending only on
`β, p, m, N` ([Dacorogna, Proposition 2.32]).

* `CoordConvexOn.toReal_sub_le_growth`: the estimate in coordinates, by changing one coordinate at
  a time and applying the one-coordinate bound of the library (`CoordConvexOn.sub_le_single`) in
  the cube of radius `R = 1 + max(|y|,|y'|)` centred at `0`;
* `citedZLipschitz`: the cited estimate, for `1 ≤ p < ∞`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

section Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[Dacorogna, Prop. 2.32]** in coordinates: a finite coordinatewise convex `g` with
`g(y) ≤ b(1+|y|^q)`, `q ≥ 1`, satisfies
`g(y) - g(y') ≤ #ι · b(1+2^q) (1 + max(|y|,|y'|))^{q-1} |y - y'|`. -/
theorem CoordConvexOn.toReal_sub_le_growth {g : (ι → ℝ) → ℝ≥0∞} (hg : CoordConvexOn univ g)
    (hfin : ∀ y, g y ≠ ⊤) {b q : ℝ} (hb : 0 ≤ b) (hq : 1 ≤ q)
    (hgr : ∀ y, g y ≤ ENNReal.ofReal (b * (1 + ‖y‖ ^ q))) (y y' : ι → ℝ) :
    (g y).toReal - (g y').toReal ≤
      Fintype.card ι * (b * (1 + 2 ^ q)) * (1 + max ‖y‖ ‖y'‖) ^ (q - 1) * ‖y - y'‖ := by
  classical
  set R := 1 + max ‖y‖ ‖y'‖ with hRdef
  have hR1 : 1 ≤ R := by have := le_max_left ‖y‖ ‖y'‖; have := norm_nonneg y; linarith
  have hR0 : 0 < R := by linarith
  set A := b * (1 + (2 * R) ^ q)
  have hA : ∀ z ∈ closedBall (0 : ι → ℝ) (2 * R), (g z).toReal ≤ A := fun z hz => by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hgr z)).trans ?_
    rw [mem_closedBall_zero_iff] at hz
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)) 1) hb
  have hB : ∀ z ∈ closedBall (0 : ι → ℝ) (2 * R), (0 : ℝ) ≤ (g z).toReal :=
    fun z _ => ENNReal.toReal_nonneg
  -- the points of the coordinate path lie in the cube of radius `R`
  have hmem : ∀ s : Finset ι,
      (fun i => if i ∈ s then y i else y' i) ∈ closedBall (0 : ι → ℝ) R := fun s => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0.le]
    intro i
    split_ifs
    · exact (norm_le_pi_norm y i).trans (by rw [hRdef]; linarith [le_max_left ‖y‖ ‖y'‖])
    · exact (norm_le_pi_norm y' i).trans (by rw [hRdef]; linarith [le_max_right ‖y‖ ‖y'‖])
  have key : ∀ s : Finset ι, (g (fun i => if i ∈ s then y i else y' i)).toReal -
      (g y').toReal ≤ s.card * (A / R * ‖y - y'‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      set z : ι → ℝ := fun j => if j ∈ s then y j else y' j
      have hz' : (fun j => if j ∈ insert i s then y j else y' j) =
          z + (y i - y' i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [z, hi]
        · simp [z, hj, Finset.mem_insert]
      have hstep := hg.sub_le_single (fun y _ => hfin y) hR0 (subset_univ _) hA hB (hmem s)
        (hz' ▸ hmem (insert i s))
      rw [← hz'] at hstep
      have hh : |y i - y' i| ≤ ‖y - y'‖ := by
        have := norm_le_pi_norm (y - y') i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have hAR : 0 ≤ (A - 0) / R := by
        have : 0 ≤ A := by positivity
        rw [sub_zero]; positivity
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have := mul_le_mul_of_nonneg_left hh hAR
      rw [sub_zero] at this hstep
      linarith
  have hfull := key Finset.univ
  simp only [Finset.mem_univ, if_true, Finset.card_univ] at hfull
  refine hfull.trans ?_
  -- `A / R ≤ b(1+2^q) R^{q-1}`
  have hAR : A / R ≤ b * (1 + 2 ^ q) * R ^ (q - 1) := by
    have h1 : (1 : ℝ) / R ≤ R ^ (q - 1) :=
      (div_le_one hR0 |>.2 hR1).trans (Real.one_le_rpow hR1 (by linarith))
    have h2 : (2 * R) ^ q / R = 2 ^ q * R ^ (q - 1) := by
      rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_sub_one hR0.ne', mul_div_assoc]
    calc A / R = b * (1 / R + (2 * R) ^ q / R) := by simp only [A]; ring
      _ ≤ b * (R ^ (q - 1) + 2 ^ q * R ^ (q - 1)) := by rw [h2]; gcongr
      _ = _ := by ring
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) * (A / R * ‖y - y'‖)
      ≤ Fintype.card ι * (b * (1 + 2 ^ q) * R ^ (q - 1) * ‖y - y'‖) := by gcongr
    _ = _ := by ring

end Coord

/-- `(1 + max(a,b))^s ≤ 2^s (1 + a^s + b^s)` for `a, b, s ≥ 0`. -/
theorem one_add_max_rpow_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (1 + max a b) ^ s ≤ 2 ^ s * (1 + a ^ s + b ^ s) := by
  have hM : 1 + max a b ≤ 2 * max 1 (max a b) := by
    have := le_max_left 1 (max a b); have := le_max_right 1 (max a b); linarith
  calc (1 + max a b) ^ s ≤ (2 * max 1 (max a b)) ^ s :=
        Real.rpow_le_rpow (by positivity) hM hs
    _ = 2 ^ s * (max 1 (max a b)) ^ s := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ s * (1 + a ^ s + b ^ s) := by
        gcongr
        rcases max_choice 1 (max a b) with h | h <;> rw [h]
        · rw [Real.one_rpow]; linarith [Real.rpow_nonneg ha s, Real.rpow_nonneg hb s]
        · rcases max_choice a b with h' | h' <;> rw [h']
          · linarith [Real.rpow_nonneg hb s]
          · linarith [Real.rpow_nonneg ha s]

variable {N m : ℕ}

/-- **The cited estimate (`Lipschitz-EsTiMaTe-OnZW`)** holds for `1 ≤ p < ∞`. -/
theorem citedZLipschitz {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) : CitedZLipschitz N m p := by
  intro β hβ
  set q := p.toReal
  have hq : 1 ≤ q := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  set e := matCoordEquiv m N
  set C₂ := ‖(e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N)‖
  set b := β * (1 + C₂ ^ q)
  have hb : 0 ≤ b := by positivity
  set L := Fintype.card (Fin m × Fin N) * (b * (1 + 2 ^ q)) * 2 ^ (q - 1)
  refine ⟨L, by positivity, fun Lf _ hZ x ξ ζ => ?_⟩
  set f := Zenv Lf x
  have hgrowth : ∀ ξ, f ξ ≤ ENNReal.ofReal (β * (1 + ‖ξ‖ ^ q)) := fun ξ => by
    refine (hZ x ξ).trans (le_of_eq ?_)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul hβ]
  have hfin : ∀ ξ, f ξ ≠ ⊤ := fun ξ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgrowth ξ)
  have hR1 : RankOneConvexOn univ f := citedFonsecaRankOne Lf ‹_› x hfin
  have hcoord := hR1.coordConvex
  rw [image_univ_of_surjective e.surjective] at hcoord
  set g : (Fin m × Fin N → ℝ) → ℝ≥0∞ := fun z => f (e.symm z)
  have hgr : ∀ y, g y ≤ ENNReal.ofReal (b * (1 + ‖y‖ ^ q)) := fun y => by
    refine (hgrowth _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ‖e.symm y‖ ≤ C₂ * ‖y‖ := (e.symm : (Fin m × Fin N → ℝ) →L[ℝ] Mat m N).le_opNorm y
    have h2 : ‖e.symm y‖ ^ q ≤ C₂ ^ q * ‖y‖ ^ q := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ C₂) (norm_nonneg y)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
    have h3 : 0 ≤ C₂ ^ q * ‖y‖ ^ q := by positivity
    have h4 : 0 ≤ ‖y‖ ^ q := by positivity
    have h5 : (0 : ℝ) ≤ C₂ ^ q := by positivity
    calc β * (1 + ‖e.symm y‖ ^ q) ≤ β * (1 + C₂ ^ q * ‖y‖ ^ q) := by gcongr
      _ ≤ β * ((1 + C₂ ^ q) * (1 + ‖y‖ ^ q)) := by gcongr; nlinarith
      _ = b * (1 + ‖y‖ ^ q) := by simp only [b]; ring
  have hmain := CoordConvexOn.toReal_sub_le_growth hcoord (fun y => hfin _) hb hq hgr (e ξ) (e ζ)
  simp only [g, ContinuousLinearEquiv.symm_apply_apply] at hmain
  -- back to matrices
  have hyξ : ‖e ξ‖ ≤ ‖ξ‖ := matCoordEquiv_norm_le ξ
  have hyζ : ‖e ζ‖ ≤ ‖ζ‖ := matCoordEquiv_norm_le ζ
  have hyd : ‖e ξ - e ζ‖ ≤ ‖ξ - ζ‖ := by rw [← map_sub]; exact matCoordEquiv_norm_le _
  have hRle : (1 + max ‖e ξ‖ ‖e ζ‖) ^ (q - 1) ≤ 2 ^ (q - 1) * (1 + ‖ξ‖ ^ (q - 1) + ‖ζ‖ ^ (q - 1)) :=
    (Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)).trans
      (one_add_max_rpow_le (norm_nonneg _) (norm_nonneg _) (by linarith))
  set D := L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (q - 1) + ‖ζ‖ ^ (q - 1))
  have hD : (f ξ).toReal ≤ (f ζ).toReal + D := by
    have hK : (0 : ℝ) ≤ Fintype.card (Fin m × Fin N) * (b * (1 + 2 ^ q)) := by positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_left hRle hK) hyd (norm_nonneg _) (by positivity)
    have hD' : D = Fintype.card (Fin m × Fin N) * (b * (1 + 2 ^ q)) *
        (2 ^ (q - 1) * (1 + ‖ξ‖ ^ (q - 1) + ‖ζ‖ ^ (q - 1))) * ‖ξ - ζ‖ := by
      simp only [D, L]; ring
    linarith
  have hD0 : 0 ≤ D := by positivity
  calc f ξ = ENNReal.ofReal (f ξ).toReal := (ENNReal.ofReal_toReal (hfin ξ)).symm
    _ ≤ ENNReal.ofReal ((f ζ).toReal + D) := ENNReal.ofReal_le_ofReal hD
    _ = f ζ + ENNReal.ofReal D := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hD0, ENNReal.ofReal_toReal (hfin ζ)]

end StochHomog
