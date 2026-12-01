import StochHomog.Application

/-!
# Proof of the cited Lemma `BenBelgacem-lemma`

If `|det ξ| ≥ γ ⇒ L(ξ) ≤ δ̃(1+|ξ|ᵖ)`, then `𝓡L(ξ) ≤ β(1+|ξ|ᵖ)` with `β` depending only on
`γ, δ̃, N, p` (`citedBenBelgacem`).

The proof is a direct lamination argument (it differs from Ben Belgacem's, which uses singular
values). With `K = 2N! + 2γ + 1` and `c = K(1+|ξ|)`, the diagonal entries of `ξ` are replaced one
at a time by `±c` (rank-one directions `eₖ ⊗ eₖ`), the off-diagonal entries being kept: this is a
laminate of order `N` with barycenter `ξ`. Its `2ᴺ` leaves `A` have
`|det A| ≥ cᴺ - N!|ξ|cᴺ⁻¹ ≥ cᴺ/2 ≥ γ` (Leibniz formula, `abs_det_ge_of_diag`) and `|A| ≤ Nc`, so
`𝓡L(A) ≤ L(A) ≤ δ̃(1+(Nc)ᵖ)`, and the rank-one convexity of `𝓡L` propagates this bound to `ξ`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ}

/-- The entry `(i,j)` of `A ∈ 𝕄^{N×N}`. -/
noncomputable def ent (A : Mat N N) (i j : Fin N) : ℝ := matCoordEquiv N N A (i, j)

theorem abs_ent_le (A : Mat N N) (i j : Fin N) : |ent A i j| ≤ ‖A‖ := by
  have := norm_le_pi_norm (matCoordEquiv N N A) (i, j)
  rw [Real.norm_eq_abs] at this
  exact this.trans (matCoordEquiv_norm_le A)

theorem ent_add (A B : Mat N N) (i j : Fin N) : ent (A + B) i j = ent A i j + ent B i j := by
  simp [ent]

theorem ent_sub (A B : Mat N N) (i j : Fin N) : ent (A - B) i j = ent A i j - ent B i j := by
  simp [ent]

theorem ent_smul_rankOne (x : ℝ) (k i j : Fin N) :
    ent (x • rankOne (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))) i j =
      if i = k ∧ j = k then x else 0 := by
  simp only [ent, map_smul, Pi.smul_apply, matCoordEquiv_rankOne, smul_eq_mul]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

theorem mdet_eq_det_ent (A : Mat N N) : mdet A = Matrix.det (Matrix.of fun i j => ent A i j) := by
  rw [mdet, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

/-- `|A| ≤ N b` if all entries of `A` are bounded by `b`. -/
theorem norm_le_of_ent {A : Mat N N} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |ent A i j| ≤ b) :
    ‖A‖ ≤ N * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hv : A v = ∑ j, v j • A (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hent : ∀ j, A (Pi.single j 1) i = ent A i j := fun j => by
    simp [ent, matCoordEquiv_apply]
  rw [hv, Real.norm_eq_abs, Finset.sum_apply]
  calc |∑ j, (v j • A (Pi.single j 1)) i| ≤ ∑ j, |(v j • A (Pi.single j 1)) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, b * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, hent, mul_comm]
        have := norm_le_pi_norm v j
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul (h i j) this (abs_nonneg _) hb
    _ = N * b * ‖v‖ := by simp [Finset.card_univ]; ring

/-- Leibniz formula estimate: if `|Mᵢᵢ| = c` and `|Mᵢⱼ| ≤ m ≤ c` for `i ≠ j`, then
`|det M| ≥ cᴺ - N! m cᴺ⁻¹`. -/
theorem abs_det_ge_of_diag (M : Matrix (Fin N) (Fin N) ℝ) {c m : ℝ} (hm0 : 0 ≤ m)
    (hmc : m ≤ c) (hd : ∀ i, |M i i| = c) (ho : ∀ i j, i ≠ j → |M i j| ≤ m) :
    c ^ N - (N.factorial : ℝ) * m * c ^ (N - 1) ≤ |M.det| := by
  have hc0 : 0 ≤ c := hm0.trans hmc
  have hle : ∀ (σ : Equiv.Perm (Fin N)) i, |M (σ i) i| ≤ c := fun σ i => by
    by_cases h : σ i = i
    · rw [h, hd]
    · exact (ho _ _ h).trans hmc
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have h1 : |Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) • ∏ i, M ((1 : Equiv.Perm (Fin N)) i) i| =
      c ^ N := by
    simp [Finset.abs_prod, hd, Finset.prod_const, Finset.card_univ]
  have h2 : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
      Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ (N.factorial : ℝ) * m * c ^ (N - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
        |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤ m * c ^ (N - 1) := by
      intro σ hσ
      have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
      obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ i := by
        by_contra h
        push Not at h
        exact hσ1 (Equiv.ext h)
      have habs : |Equiv.Perm.sign σ • ∏ i, M (σ i) i| = ∏ i, |M (σ i) i| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
      rw [habs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      refine mul_le_mul (ho _ _ hi₀) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hm0
      refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hle σ i).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (1 : Equiv.Perm (Fin N))).card : ℝ) ≤ N.factorial := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) (a := 1)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
      exact_mod_cast this
    have : 0 ≤ m * c ^ (N - 1) := by positivity
    nlinarith
  have h3 := abs_add_le (Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) • ∏ i, M ((1 : Equiv.Perm (Fin N)) i) i +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
    (-(∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), Equiv.Perm.sign σ • ∏ i, M (σ i) i))
  rw [add_neg_cancel_right, abs_neg, h1] at h3
  linarith

/-- `δ(1 + xᵠ)` in `ℝ≥0∞`. -/
theorem ofReal_mul_one_add_rpow {δ x q : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    ENNReal.ofReal δ * (1 + ENNReal.ofReal x ^ q) = ENNReal.ofReal (δ * (1 + x ^ q)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx hq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hδ]

/-- `(1+a)^q ≤ 2^q (1+a^q)` for `a, q ≥ 0`. -/
theorem one_add_rpow_le {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    (1 + a) ^ q ≤ 2 ^ q * (1 + a ^ q) := by
  have hM : 1 + a ≤ 2 * max 1 a := by
    have := le_max_left 1 a; have := le_max_right 1 a; linarith
  calc (1 + a) ^ q ≤ (2 * max 1 a) ^ q := Real.rpow_le_rpow (by positivity) hM hq
    _ = 2 ^ q * (max 1 a) ^ q := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ q * (1 + a ^ q) := by
        gcongr
        rcases max_choice 1 a with h | h <;> rw [h]
        · rw [Real.one_rpow]; linarith [Real.rpow_nonneg ha q]
        · linarith

/-- **Lemma `BenBelgacem-lemma`**: the cited result `CitedBenBelgacem` holds. -/
theorem citedBenBelgacem [NeZero N] (p : ℝ≥0∞) : CitedBenBelgacem N p := by
  intro γ δ hγ hδ
  set q := p.toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  set K : ℝ := 2 * N.factorial + 2 * γ + 1
  have hK1 : 1 ≤ K := by have : (0 : ℝ) ≤ N.factorial := by positivity
                         simp only [K]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  set β := δ * (1 + (N * K) ^ q * 2 ^ q)
  refine ⟨β, by positivity, fun L _ hL ξ => ?_⟩
  set c := K * (1 + ‖ξ‖)
  have hc1 : K ≤ c := le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg ξ])
  have hξc : ‖ξ‖ ≤ c := by
    have : 1 + ‖ξ‖ ≤ c := le_mul_of_one_le_left (by positivity) hK1
    linarith
  have hc0 : 0 < c := by linarith
  set M := ENNReal.ofReal δ * (1 + ENNReal.ofReal (N * c) ^ q)
  -- the family of matrices of the laminate
  set F : Mat N N → Prop := fun A =>
    (∀ i j, i ≠ j → ent A i j = ent ξ i j) ∧ ∀ i, |ent A i i| ≤ c
  -- the leaves
  have hleaf : ∀ A, F A → (∀ i, |ent A i i| = c) → Renv L A ≤ M := by
    intro A hA hdiag
    have hent : ∀ i j, |ent A i j| ≤ c := fun i j => by
      by_cases hij : i = j
      · subst hij; exact hA.2 i
      · rw [hA.1 i j hij]; exact (abs_ent_le ξ i j).trans hξc
    have hnorm : ‖A‖ ≤ N * c := norm_le_of_ent hc0.le hent
    have hdet : γ ≤ |mdet A| := by
      rw [mdet_eq_det_ent]
      have h := abs_det_ge_of_diag (Matrix.of fun i j => ent A i j) (norm_nonneg ξ) hξc
        (fun i => by simpa using hdiag i)
        (fun i j hij => by simpa [hA.1 i j hij] using abs_ent_le ξ i j)
      have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))).symm
      have hcpow : c ^ N = c * c ^ (N - 1) := by rw [hN, pow_succ, Nat.add_sub_cancel]; ring
      have hfac : (N.factorial : ℝ) * ‖ξ‖ ≤ c / 2 := by
        have : 2 * (N.factorial : ℝ) * ‖ξ‖ ≤ K * (1 + ‖ξ‖) := by
          have h0 : (0 : ℝ) ≤ N.factorial := by positivity
          nlinarith [norm_nonneg ξ]
        linarith
      have hcN1 : 0 ≤ c ^ (N - 1) := by positivity
      have hcN : 1 ≤ c ^ (N - 1) := one_le_pow₀ (by linarith)
      have : c / 2 ≤ c ^ N - (N.factorial : ℝ) * ‖ξ‖ * c ^ (N - 1) := by
        rw [hcpow]
        have := mul_le_mul_of_nonneg_right hfac hcN1
        nlinarith
      have hKγ : γ ≤ K / 2 := by
        have : (0 : ℝ) ≤ N.factorial := by positivity
        simp only [K]; linarith
      linarith
    calc Renv L A ≤ L A := Renv_le L A
      _ ≤ ENNReal.ofReal δ * (1 + ‖A‖ₑ ^ q) := hL A hdet
      _ ≤ M := by
          show _ ≤ ENNReal.ofReal δ * (1 + ENNReal.ofReal (N * c) ^ q)
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hnorm
  -- the induction along the laminate
  have hind : ∀ k : ℕ, ∀ A, F A → (∀ i : Fin N, k ≤ (i : ℕ) → |ent A i i| = c) →
      Renv L A ≤ M := by
    intro k
    induction k with
    | zero => exact fun A hA h => hleaf A hA fun i => h i (Nat.zero_le _)
    | succ k ih =>
      intro A hA hk
      by_cases hkN : k < N
      swap
      · exact ih A hA fun i hi => absurd (lt_of_le_of_lt hi i.2) hkN
      set i₀ : Fin N := ⟨k, hkN⟩
      by_cases hc : |ent A i₀ i₀| = c
      · refine ih A hA fun i hi => ?_
        rcases eq_or_lt_of_le hi with h | h
        · have : i = i₀ := Fin.ext h.symm
          rw [this]; exact hc
        · exact hk i h
      have ha : |ent A i₀ i₀| < c := lt_of_le_of_ne (hA.2 i₀) hc
      set a := ent A i₀ i₀
      have ha' := abs_lt.1 ha
      set e : Sp N := Pi.single i₀ 1
      set R := rankOne e e
      set s := 2 * c
      set t := (a + c) / (2 * c)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hts : t * s = a + c := by simp only [t, s]; field_simp
      have h1ts : (1 - t) * s = c - a := by
        have : (1 - t) * s = s - t * s := by ring
        rw [this, hts]; simp only [s]; ring
      set A₁ := A + ((1 - t) * s) • R
      set A₂ := A - (t * s) • R
      have hA₁ : ∀ i j, ent A₁ i j = if i = i₀ ∧ j = i₀ then c else ent A i j := fun i j => by
        simp only [A₁, R, e, ent_add, ent_smul_rankOne]
        split_ifs with h
        · rw [h.1, h.2, h1ts]; simp only [a]; ring
        · ring
      have hA₂ : ∀ i j, ent A₂ i j = if i = i₀ ∧ j = i₀ then -c else ent A i j := fun i j => by
        simp only [A₂, R, e, ent_sub, ent_smul_rankOne]
        split_ifs with h
        · rw [h.1, h.2, hts]; simp only [a]; ring
        · ring
      have hF : ∀ (B : Mat N N) (v : ℝ), |v| = c →
          (∀ i j, ent B i j = if i = i₀ ∧ j = i₀ then v else ent A i j) →
          F B ∧ ∀ i : Fin N, k ≤ (i : ℕ) → |ent B i i| = c := by
        intro B v hv hB
        refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i hi => ?_⟩
        · rw [hB, if_neg (fun h => hij (h.1.trans h.2.symm))]; exact hA.1 i j hij
        · rw [hB]; split_ifs
          · exact hv.le
          · exact hA.2 i
        · rw [hB]
          split_ifs with h
          · exact hv
          · have hne : i ≠ i₀ := fun h' => h ⟨h', h'⟩
            have : k ≠ (i : ℕ) := fun h' => hne (Fin.ext h'.symm)
            exact hk i (lt_of_le_of_ne hi this)
      obtain ⟨hF₁, hk₁⟩ := hF A₁ c (abs_of_pos hc0) hA₁
      obtain ⟨hF₂, hk₂⟩ := hF A₂ (-c) (by rw [abs_neg, abs_of_pos hc0]) hA₂
      have he : e ≠ 0 := by
        intro h; have := congrFun h i₀; simp [e] at this
      have hen : ‖e‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hj : j = i₀ <;> simp [e, hj]
        · simpa [e] using norm_le_pi_norm e i₀
      have hconv := rankOneConvexOn_Renv L A (mem_univ _) e he e hen s t ⟨ht0, ht1⟩
      calc Renv L A ≤ ENNReal.ofReal t * Renv L A₁ + ENNReal.ofReal (1 - t) * Renv L A₂ := hconv
        _ ≤ ENNReal.ofReal t * M + ENNReal.ofReal (1 - t) * M := by
            gcongr
            · exact ih A₁ hF₁ hk₁
            · exact ih A₂ hF₂ hk₂
        _ = M := by
            rw [← add_mul, ← ENNReal.ofReal_add ht0.le (by linarith)]
            simp
  have hξ : Renv L ξ ≤ M :=
    hind N ξ ⟨fun _ _ _ => rfl, fun i => (abs_ent_le ξ i i).trans hξc⟩
      fun i hi => absurd i.2 (not_lt.2 hi)
  refine hξ.trans ?_
  -- `δ(1 + (Nc)ᵠ) ≤ β(1 + |ξ|ᵠ)`
  show ENNReal.ofReal δ * (1 + ENNReal.ofReal (N * c) ^ q) ≤ _
  rw [ofReal_mul_one_add_rpow hδ.le (by positivity) hq, ← ofReal_norm,
    ofReal_mul_one_add_rpow (by positivity) (norm_nonneg _) hq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (N * c) ^ q = (N * K) ^ q * (1 + ‖ξ‖) ^ q := by
    rw [show N * c = (N * K) * (1 + ‖ξ‖) by simp only [c]; ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have h2 := one_add_rpow_le (norm_nonneg ξ) hq
  have h3 : 0 ≤ (N * K) ^ q := by positivity
  have h4 : 0 ≤ ‖ξ‖ ^ q := by positivity
  have h5 : (0 : ℝ) ≤ 2 ^ q := by positivity
  rw [h1]
  calc δ * (1 + (N * K) ^ q * (1 + ‖ξ‖) ^ q)
      ≤ δ * (1 + (N * K) ^ q * (2 ^ q * (1 + ‖ξ‖ ^ q))) := by gcongr
    _ ≤ β * (1 + ‖ξ‖ ^ q) := by
        simp only [β]
        have : 0 ≤ (N * K) ^ q * 2 ^ q * ‖ξ‖ ^ q := by positivity
        nlinarith [mul_nonneg hδ.le h4, mul_nonneg hδ.le this]

end StochHomog
