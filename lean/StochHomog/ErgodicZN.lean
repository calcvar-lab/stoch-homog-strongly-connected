import StochHomog.Birkhoff
import StochHomog.Ergodic

/-!
# The pointwise ergodic theorem on boxes of `ℤᴺ` (bounded functions)

For a dynamical system `(T_z)_{z∈ℤᴺ}` and a bounded measurable `f`, the box sums
`∑_{z∈[p,q)} f(T_z ω)` are `|[p,q)| 𝔼^𝓘 f(ω) + o(Dᴺ)`, uniformly over the boxes contained in
`[-D,D]ᴺ` (`ae_boxSum_uniform`). The proof is by induction on the set of active coordinates, using
the two-sided one-dimensional theorem `ZAct1.exists_limit_uniform` along each coordinate axis and an
error function (supremum of the normalized errors), whose ergodic averages are small by
dominated convergence and Markov's inequality.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace StochHomog

variable {N : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The coordinate vector `eᵢ ∈ ℤᴺ`. -/
def ez (i : Fin N) : Fin N → ℤ := Pi.single i 1

/-- The box `[p,q) ∩ ℤᴺ`. -/
noncomputable def boxZ (p q : Fin N → ℤ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun k => Finset.Ico (p k) (q k)

/-- Its volume `∏ (qₖ - pₖ)`. -/
def volZ (p q : Fin N → ℤ) : ℝ := ∏ k, ((q k - p k : ℤ) : ℝ)

/-- Admissible boxes: active coordinates in `s` within `[-D,D]`, the others `[0,1)`. -/
def AdmBox (s : Finset (Fin N)) (D : ℕ) (p q : Fin N → ℤ) : Prop :=
  (∀ k, p k ≤ q k) ∧ (∀ k ∈ s, -(D : ℤ) ≤ p k ∧ q k ≤ D) ∧ (∀ k ∉ s, p k = 0 ∧ q k = 1)

theorem mem_boxZ {p q z : Fin N → ℤ} : z ∈ boxZ p q ↔ ∀ k, p k ≤ z k ∧ z k < q k := by
  simp [boxZ, Fintype.mem_piFinset]

theorem card_boxZ {p q : Fin N → ℤ} (h : ∀ k, p k ≤ q k) : ((boxZ p q).card : ℝ) = volZ p q := by
  rw [boxZ, Fintype.card_piFinset, volZ]
  push_cast
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Int.card_Ico]
  have := Int.toNat_of_nonneg (sub_nonneg.2 (h k))
  exact_mod_cast this

theorem volZ_nonneg {p q : Fin N → ℤ} (h : ∀ k, p k ≤ q k) : 0 ≤ volZ p q :=
  Finset.prod_nonneg fun k _ => by
    have : (p k : ℝ) ≤ q k := by exact_mod_cast h k
    push_cast; linarith

theorem volZ_le {s : Finset (Fin N)} {D : ℕ} {p q : Fin N → ℤ} (h : AdmBox s D p q) :
    volZ p q ≤ (2 * D : ℝ) ^ s.card := by
  classical
  rw [volZ, ← Finset.prod_mul_prod_compl s]
  have h1 : ∏ k ∈ sᶜ, ((q k - p k : ℤ) : ℝ) = 1 := Finset.prod_eq_one fun k hk => by
    have := h.2.2 k (Finset.mem_compl.1 hk); rw [this.1, this.2]; simp
  rw [h1, mul_one, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun k _ => by
    have : (p k : ℝ) ≤ q k := by exact_mod_cast h.1 k
    push_cast; linarith) fun k hk => ?_
  have := h.2.1 k hk
  have h' : ((q k - p k : ℤ) : ℝ) ≤ ((2 * D : ℤ) : ℝ) := by exact_mod_cast (by omega)
  push_cast at h' ⊢; linarith

variable (S : DynSystem P N)

/-- The box sum `∑_{z∈[p,q)} f(T_z ω)`. -/
noncomputable def boxSum (f : Ω → ℝ) (ω : Ω) (p q : Fin N → ℤ) : ℝ :=
  ∑ z ∈ boxZ p q, f (S.T z ω)

theorem abs_boxSum_le {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (ω : Ω) {p q : Fin N → ℤ}
    (h : ∀ k, p k ≤ q k) : |boxSum S f ω p q| ≤ B * volZ p q := by
  rw [boxSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hB _).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_boxZ h, mul_comm]

/-- The action along the axis `i`, as a `ℤ`-action. -/
def axisAct (i : Fin N) : ZAct1 P where
  U j := S.T (j • ez i)
  zero ω := by simp [S.T_zero]
  add a b ω := by rw [S.T_add, add_smul]
  mp a := S.preserving _

/-- Splitting a box along the coordinate `i`. -/
theorem boxSum_split (f : Ω → ℝ) (ω : Ω) (i : Fin N) {p q : Fin N → ℤ} :
    boxSum S f ω p q = ∑ j ∈ Finset.Ico (p i) (q i),
      boxSum S f ((axisAct S i).U j ω) (update p i (0 : ℤ)) (update q i (1 : ℤ)) := by
  classical
  simp only [boxSum, axisAct]
  rw [← Finset.sum_product']
  refine (Finset.sum_bij' (fun (z : Fin N → ℤ) _ => (z i, update z i (0 : ℤ)))
    (fun (x : ℤ × (Fin N → ℤ)) _ => x.2 + x.1 • ez i) ?_ ?_ ?_ ?_ ?_)
  · intro z hz
    rw [mem_boxZ] at hz
    refine Finset.mem_product.2 ⟨Finset.mem_Ico.2 (hz i), mem_boxZ.2 fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp
    · simp [update_of_ne hk, hz k]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.1 hx
    rw [mem_boxZ] at hx2 ⊢
    intro k
    by_cases hk : k = i
    · subst hk
      have h0 := hx2 k; simp at h0
      have : x.2 k = 0 := by omega
      simp [ez, this, Finset.mem_Ico.1 hx1]
    · have := hx2 k
      simp [update_of_ne hk] at this
      simp [ez, Pi.single_apply, hk, this]
  · intro z _
    ext k
    by_cases hk : k = i
    · subst hk; simp [ez]
    · simp [ez, update_of_ne hk, Pi.single_apply, hk]
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.1 hx
    rw [mem_boxZ] at hx2
    have h0 : x.2 i = 0 := by have := hx2 i; simp at this; omega
    ext
    · simp [ez, h0]
    · rename_i k
      by_cases hk : k = i
      · subst hk; simp [h0]
      · simp [ez, update_of_ne hk, Pi.single_apply, hk]
  · intro z _
    simp only
    rw [S.T_add]
    congr 2
    ext k
    by_cases hk : k = i
    · subst hk; simp [ez]
    · simp [ez, update_of_ne hk, Pi.single_apply, hk]

theorem volZ_split (i : Fin N) (p q : Fin N → ℤ) :
    volZ p q = ((q i - p i : ℤ) : ℝ) * volZ (update p i (0 : ℤ)) (update q i (1 : ℤ)) := by
  classical
  rw [volZ, volZ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [update_self, sub_zero, Int.cast_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hk), update_of_ne (Finset.ne_of_mem_erase hk)]

theorem axisAct_U_one (i : Fin N) (ω : Ω) : (axisAct S i).U 1 ω = S.T (ez i) ω := by
  simp [axisAct]

theorem axisAct_comm (i k : Fin N) (j : ℤ) (ω : Ω) :
    (axisAct S i).U j (S.T (ez k) ω) = S.T (ez k) ((axisAct S i).U j ω) := by
  simp only [axisAct, S.T_add, add_comm]

/-- The uniform box estimate at `ω`, on the active coordinates `s`. -/
def GoodBox (s : Finset (Fin N)) (f F : Ω → ℝ) (ω : Ω) : Prop :=
  ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q, AdmBox s D p q →
    |boxSum S f ω p q - volZ p q * F ω| ≤ η * D ^ s.card

theorem boxZ_zero_one : boxZ (0 : Fin N → ℤ) 1 = {0} := by
  ext z
  simp only [mem_boxZ, Finset.mem_singleton, Pi.zero_apply, Pi.one_apply]
  constructor
  · intro h; funext k; have := h k; simp; omega
  · rintro rfl k; simp

theorem measurable_boxSum {f : Ω → ℝ} (hf : Measurable f) (p q : Fin N → ℤ) :
    Measurable fun ω => boxSum S f ω p q :=
  Finset.measurable_sum _ fun z _ => hf.comp (S.measurable_T z)

/-- Uniqueness of the limit along the axis `i`. -/
theorem eq_of_uniform (A : ZAct1 P) {g : Ω → ℝ} {F : Ω → ℝ} {ω₁ ω₂ : Ω}
    (h₁ : ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : ℤ, -(D : ℤ) ≤ p → p ≤ q →
      q ≤ D → |∑ j ∈ Finset.Ico p q, g (A.U j ω₁) - (q - p) * F ω₁| ≤ η * D)
    (h₂ : ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : ℤ, -(D : ℤ) ≤ p → p ≤ q →
      q ≤ D → |∑ j ∈ Finset.Ico p q, g (A.U j ω₂) - (q - p) * F ω₂| ≤ η * D)
    (heq : ∀ j, g (A.U j ω₁) = g (A.U j ω₂)) : F ω₁ = F ω₂ := by
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨R₁, hR₁⟩ := h₁ (η / 2) (by positivity)
  obtain ⟨R₂, hR₂⟩ := h₂ (η / 2) (by positivity)
  set D := max (max R₁ R₂) 1
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast le_max_right _ _
  have a := hR₁ D (le_max_left _ _ |>.trans' (le_max_left _ _)) 0 D (by simp) (by simp) le_rfl
  have b := hR₂ D (le_max_left _ _ |>.trans' (le_max_right _ _)) 0 D (by simp) (by simp) le_rfl
  simp only [Int.cast_natCast, Int.cast_zero, sub_zero] at a b
  rw [Finset.sum_congr rfl fun j _ => heq j] at a
  rw [Real.dist_eq]
  have : (D : ℝ) * |F ω₁ - F ω₂| ≤ η * D := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < D), ← abs_mul, abs_of_pos (by linarith : (0:ℝ) < D)]
    calc |(D : ℝ) * (F ω₁ - F ω₂)| = |(∑ j ∈ Finset.Ico (0 : ℤ) D, g (A.U j ω₂) - D * F ω₂) -
          (∑ j ∈ Finset.Ico (0 : ℤ) D, g (A.U j ω₂) - D * F ω₁)| := by ring_nf
      _ ≤ η / 2 * D + η / 2 * D := (abs_sub _ _).trans (add_le_add b a)
      _ = η * D := by ring
  nlinarith

/-! ### The error function -/

section ErrBox

open Classical

/-- `sup_{D' ≥ D₀} sup_{adm. boxes in [-D',D']} |box sum - vol F| / D'^{|s|}`. -/
noncomputable def errBox (s : Finset (Fin N)) (f F : Ω → ℝ) (D₀ : ℕ) (ω : Ω) : ℝ :=
  (⨆ (D' : ℕ) (p : Fin N → ℤ) (q : Fin N → ℤ),
    if D₀ ≤ D' ∧ AdmBox s D' p q then
      ENNReal.ofReal (|boxSum S f ω p q - volZ p q * F ω| / (D' : ℝ) ^ s.card) else 0).toReal

theorem errBox_term_le {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) (ω : Ω) {D' : ℕ} {p q : Fin N → ℤ} (h : AdmBox s D' p q) :
    |boxSum S f ω p q - volZ p q * F ω| / (D' : ℝ) ^ s.card ≤ 2 ^ (s.card + 1) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  have hv0 := volZ_nonneg h.1
  have hv := volZ_le h
  have hnum : |boxSum S f ω p q - volZ p q * F ω| ≤ 2 * B * volZ p q := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hv0]
    have := abs_boxSum_le S hB ω h.1
    nlinarith [hFB ω]
  rcases Nat.eq_zero_or_pos D' with hD | hD
  · subst hD
    rcases Nat.eq_zero_or_pos s.card with hc | hc
    · rw [hc, pow_zero, div_one]
      rw [hc, pow_zero] at hv
      calc _ ≤ 2 * B * volZ p q := hnum
        _ ≤ 2 * B * 1 := by gcongr
        _ = 2 ^ (0 + 1) * B := by ring
    · rw [Nat.cast_zero, zero_pow hc.ne', div_zero]; positivity
  · have hD' : (0 : ℝ) < D' := by exact_mod_cast hD
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * B * volZ p q := hnum
      _ ≤ 2 * B * (2 * D') ^ s.card := by gcongr
      _ = 2 ^ (s.card + 1) * B * (D' : ℝ) ^ s.card := by rw [mul_pow]; ring

theorem errBox_iSup_le {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) (D₀ : ℕ) (ω : Ω) :
    (⨆ (D' : ℕ) (p : Fin N → ℤ) (q : Fin N → ℤ),
      if D₀ ≤ D' ∧ AdmBox s D' p q then
        ENNReal.ofReal (|boxSum S f ω p q - volZ p q * F ω| / (D' : ℝ) ^ s.card) else 0) ≤
      ENNReal.ofReal (2 ^ (s.card + 1) * B) := by
  refine iSup_le fun D' => iSup_le fun p => iSup_le fun q => ?_
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (errBox_term_le S hB hFB ω h.2)
  · exact zero_le

theorem errBox_nonneg (s : Finset (Fin N)) (f F : Ω → ℝ) (D₀ : ℕ) (ω : Ω) :
    0 ≤ errBox S s f F D₀ ω := ENNReal.toReal_nonneg

theorem errBox_le {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) (D₀ : ℕ) (ω : Ω) :
    errBox S s f F D₀ ω ≤ 2 ^ (s.card + 1) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  rw [errBox]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (errBox_iSup_le S (s := s) hB hFB D₀ ω))

theorem abs_errBox_le {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) (D₀ : ℕ) (ω : Ω) :
    |errBox S s f F D₀ ω| ≤ 2 ^ (s.card + 1) * B := by
  rw [abs_of_nonneg (errBox_nonneg S s f F D₀ ω)]; exact errBox_le S hB hFB D₀ ω

theorem measurable_errBox {s : Finset (Fin N)} {f F : Ω → ℝ} (hf : Measurable f)
    (hF : Measurable F) (D₀ : ℕ) : Measurable (errBox S s f F D₀) := by
  refine Measurable.ennreal_toReal ?_
  refine Measurable.iSup fun D' => Measurable.iSup fun p => Measurable.iSup fun q => ?_
  split_ifs
  · exact ENNReal.measurable_ofReal.comp
      ((((measurable_boxSum S hf p q).sub (hF.const_mul _)).abs).div_const _)
  · exact measurable_const

/-- The basic estimate: for `D ≥ D₀`, `D ≥ 1`, `|box sum - vol F| ≤ Dˢ errBox_{D₀}`. -/
theorem le_errBox {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) {D₀ D : ℕ} (hD₀ : D₀ ≤ D) (hD : 1 ≤ D) (ω : Ω) {p q : Fin N → ℤ}
    (h : AdmBox s D p q) :
    |boxSum S f ω p q - volZ p q * F ω| ≤ (D : ℝ) ^ s.card * errBox S s f F D₀ ω := by
  classical
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hle : ENNReal.ofReal (|boxSum S f ω p q - volZ p q * F ω| / (D : ℝ) ^ s.card) ≤
      ⨆ (D' : ℕ) (p : Fin N → ℤ) (q : Fin N → ℤ),
        if D₀ ≤ D' ∧ AdmBox s D' p q then
          ENNReal.ofReal (|boxSum S f ω p q - volZ p q * F ω| / (D' : ℝ) ^ s.card) else 0 := by
    refine le_trans ?_ (le_iSup _ D)
    refine le_trans ?_ (le_iSup _ p)
    refine le_trans ?_ (le_iSup _ q)
    rw [if_pos ⟨hD₀, h⟩]
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (errBox_iSup_le S (s := s) hB hFB D₀ ω)
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  rw [div_le_iff₀ (by positivity)] at this
  rw [errBox]; linarith

theorem errBox_antitone {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) {D₀ D₁ : ℕ} (h : D₀ ≤ D₁) (ω : Ω) :
    errBox S s f F D₁ ω ≤ errBox S s f F D₀ ω := by
  classical
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (errBox_iSup_le S (s := s) hB hFB D₀ ω)) ?_
  refine iSup_mono fun D' => iSup_mono fun p => iSup_mono fun q => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h.trans h1.1, h1.2⟩ h2
  · exact zero_le
  · exact le_rfl

theorem tendsto_errBox {s : Finset (Fin N)} {f F : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B)
    (hFB : ∀ ω, |F ω| ≤ B) {ω : Ω} (hω : GoodBox S s f F ω) :
    Tendsto (fun D₀ => errBox S s f F D₀ ω) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨R, hR⟩ := hω (η / 2) (by positivity)
  refine ⟨max R 1, fun D₀ hD₀ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errBox_nonneg S s f F D₀ ω)]
  have : (⨆ (D' : ℕ) (p : Fin N → ℤ) (q : Fin N → ℤ),
      if D₀ ≤ D' ∧ AdmBox s D' p q then
        ENNReal.ofReal (|boxSum S f ω p q - volZ p q * F ω| / (D' : ℝ) ^ s.card) else 0) ≤
      ENNReal.ofReal (η / 2) := by
    refine iSup_le fun D' => iSup_le fun p => iSup_le fun q => ?_
    split_ifs with h
    · refine ENNReal.ofReal_le_ofReal ?_
      have hD' : (0 : ℝ) < D' := by
        have : 1 ≤ D' := (le_max_right R 1).trans (hD₀.trans h.1)
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      exact hR D' ((le_max_left R 1).trans (hD₀.trans h.1)) p q h.2
    · exact zero_le
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  rw [errBox]; linarith

end ErrBox

/-! ### The induction on the active coordinates -/

theorem admBox_split {s : Finset (Fin N)} {i : Fin N} (hi : i ∉ s) {D : ℕ} {p q : Fin N → ℤ}
    (h : AdmBox (insert i s) D p q) :
    AdmBox s D (update p i (0 : ℤ)) (update q i (1 : ℤ)) ∧ -(D : ℤ) ≤ p i ∧ p i ≤ q i ∧
      q i ≤ D := by
  refine ⟨⟨fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩, (h.2.1 i (Finset.mem_insert_self _ _)).1,
    h.1 i, (h.2.1 i (Finset.mem_insert_self _ _)).2⟩
  · by_cases hki : k = i
    · subst hki; simp
    · simp [update_of_ne hki, h.1 k]
  · have hki : k ≠ i := fun e => hi (e ▸ hk)
    simp only [update_of_ne hki]
    exact h.2.1 k (Finset.mem_insert_of_mem hk)
  · by_cases hki : k = i
    · subst hki; simp
    · simp only [update_of_ne hki]
      exact h.2.2 k fun h' => hk ((Finset.mem_insert.1 h').resolve_left hki)

theorem mp_induction [IsProbabilityMeasure P] (s : Finset (Fin N)) :
    ∀ f : Ω → ℝ, Measurable f → ∀ B : ℝ, (∀ ω, |f ω| ≤ B) →
      ∃ F : Ω → ℝ, Measurable F ∧ (∀ ω, |F ω| ≤ B) ∧
        (∀ i ∈ s, ∀ᵐ ω ∂P, F (S.T (ez i) ω) = F ω) ∧
        (∀ A, MeasurableSet A → (∀ i ∈ s, S.T (ez i) ⁻¹' A =ᵐ[P] A) →
          ∫ ω in A, F ω ∂P = ∫ ω in A, f ω ∂P) ∧
        ∀ᵐ ω ∂P, GoodBox S s f F ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f hf B hB
    refine ⟨f, hf, hB, by simp, fun A _ _ => rfl, Eventually.of_forall fun ω η hη => ⟨0,
      fun D _ p q h => ?_⟩⟩
    have hp : p = 0 := funext fun k => (h.2.2 k (Finset.notMem_empty k)).1
    have hq : q = 1 := funext fun k => (h.2.2 k (Finset.notMem_empty k)).2
    subst hp hq
    simp [boxSum, boxZ_zero_one, volZ, S.T_zero]
    exact hη.le
  | insert i s hi ih =>
    intro f hf B hB
    have hB0 : 0 ≤ B ∨ IsEmpty Ω := by
      by_cases h : Nonempty Ω
      · exact Or.inl ((abs_nonneg _).trans (hB h.some))
      · exact Or.inr (not_nonempty_iff.1 h)
    obtain ⟨Fs, hFsm, hFsB, hFsinv, hFsint, hFsgood⟩ := ih f hf B hB
    set U := axisAct S i
    obtain ⟨F', hF'm, hF'B, hF'inv, hF'int, hF'unif⟩ := U.exists_limit_uniform hFsm hFsB
    set K : ℝ := 2 ^ (s.card + 1) * B
    have hG := fun D₀ : ℕ => U.exists_limit_uniform (measurable_errBox S (s := s) hf hFsm D₀)
      (abs_errBox_le S hB hFsB D₀)
    choose G hGm hGB hGinv hGint hGunif using hG
    -- `G_{D₀} ≥ 0`
    have hGnn : ∀ D₀, ∀ᵐ ω ∂P, 0 ≤ G D₀ ω := by
      intro D₀
      filter_upwards [hGunif D₀] with ω hω
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨R, hR⟩ := hω η hη
      set D := max R 1
      have hD : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right R 1))
      have h := hR D (le_max_left _ _) 0 D (by simp) (by simp) le_rfl
      have hsum : 0 ≤ ∑ j ∈ Finset.Ico (0 : ℤ) D, errBox S s f Fs D₀ (U.U j ω) :=
        Finset.sum_nonneg fun j _ => errBox_nonneg S s f Fs D₀ _
      simp only [Int.cast_natCast, Int.cast_zero, sub_zero] at h
      have h' := (abs_le.1 h).2
      have : (D : ℝ) * (-η) ≤ D * G D₀ ω := by linarith
      have := le_of_mul_le_mul_left this hD
      linarith
    -- `∫ G_{D₀} → 0`
    have hGintegral : ∀ D₀, ∫ ω, G D₀ ω ∂P = ∫ ω, errBox S s f Fs D₀ ω ∂P := by
      intro D₀
      have := hGint D₀ univ MeasurableSet.univ (by simp)
      simpa [Measure.restrict_univ] using this
    have hint0 : Tendsto (fun D₀ => ∫ ω, errBox S s f Fs D₀ ω ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
        (fun D₀ => (measurable_errBox S (s := s) hf hFsm D₀).aestronglyMeasurable)
        (integrable_const K) (fun D₀ => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_errBox_le S hB hFsB D₀ ω)
        (hFsgood.mono fun ω hω => tendsto_errBox S hB hFsB hω)
      simpa using this
    have hGi : ∀ D₀, Integrable (G D₀) P := fun D₀ =>
      Integrable.of_bound (hGm D₀).aestronglyMeasurable K
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGB D₀ ω)
    have hsmall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ D₀, G D₀ ω < 1 / ((k : ℝ) + 1) := by
      rw [ae_all_iff]
      intro k
      set δ : ℝ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hnull : P (⋂ D₀ : ℕ, {ω | δ ≤ G D₀ ω}) = 0 := by
        have hle : ∀ D₀ : ℕ, δ * P.real (⋂ D₀ : ℕ, {ω | δ ≤ G D₀ ω}) ≤
            ∫ ω, errBox S s f Fs D₀ ω ∂P := by
          intro D₀
          rw [← hGintegral D₀]
          refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (hGnn D₀) (hGi D₀) δ)
          gcongr
          · exact measure_ne_top _ _
          · exact iInter_subset _ D₀
        have h0 : δ * P.real (⋂ D₀ : ℕ, {ω | δ ≤ G D₀ ω}) ≤ 0 :=
          ge_of_tendsto' hint0 hle
        have hnn : 0 ≤ P.real (⋂ D₀ : ℕ, {ω | δ ≤ G D₀ ω}) := measureReal_nonneg
        have h1 : P.real (⋂ D₀ : ℕ, {ω | δ ≤ G D₀ ω}) = 0 :=
          le_antisymm (by nlinarith) hnn
        rwa [measureReal_eq_zero_iff] at h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      simp only [mem_iInter, mem_setOf_eq, not_forall, not_le] at hω
      exact hω
    refine ⟨F', hF'm, hF'B, ?_, ?_, ?_⟩
    · -- invariance
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · filter_upwards [hF'inv] with ω hω
        rwa [axisAct_U_one] at hω
      · have hcomm : ∀ᵐ ω ∂P, ∀ j : ℤ, Fs (U.U j (S.T (ez k) ω)) = Fs (U.U j ω) := by
          rw [ae_all_iff]
          intro j
          filter_upwards [(U.mp j).quasiMeasurePreserving.ae (hFsinv k hk)] with ω hω
          rw [axisAct_comm]; exact hω
        filter_upwards [hF'unif, (S.preserving (ez k)).quasiMeasurePreserving.ae hF'unif,
          hcomm] with ω h1 h2 h3
        exact eq_of_uniform U h2 h1 h3
    · -- integrals
      intro A hAm hAinv
      rw [hF'int A hAm (by
        rw [show U.U 1 = S.T (ez i) from funext (axisAct_U_one S i)]
        exact hAinv i (Finset.mem_insert_self _ _))]
      exact hFsint A hAm fun k hk => hAinv k (Finset.mem_insert_of_mem hk)
    · -- the uniform estimate
      have hGall : ∀ᵐ ω ∂P, ∀ D₀ : ℕ, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : ℤ,
          -(D : ℤ) ≤ p → p ≤ q → q ≤ D →
            |∑ j ∈ Finset.Ico p q, errBox S s f Fs D₀ (U.U j ω) - (q - p) * G D₀ ω| ≤ η * D :=
        ae_all_iff.2 hGunif
      filter_upwards [hF'unif, hGall, hsmall] with ω hF hGω hsm
      rcases hB0 with hB0 | hempty
      swap
      · exact (hempty.false ω).elim
      intro η hη
      set c := s.card
      set η₁ : ℝ := η / (3 + 2 ^ c)
      have hη₁ : 0 < η₁ := by positivity
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη₁
      obtain ⟨D₀, hD₀⟩ := hsm k
      have hGsm : G D₀ ω < η₁ := hD₀.trans hk
      obtain ⟨R₁, hR₁⟩ := hF η₁ hη₁
      obtain ⟨R₂, hR₂⟩ := hGω D₀ η₁ hη₁
      refine ⟨max (max R₁ R₂) (max D₀ 1), fun D hD p q hpq => ?_⟩
      have hDR₁ : R₁ ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
      have hDR₂ : R₂ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
      have hDD₀ : D₀ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
      have hD1 : 1 ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
      have hDpos : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      obtain ⟨hadm', hpi, hpqi, hqi⟩ := admBox_split hi hpq
      set p' := update p i (0 : ℤ)
      set q' := update q i (1 : ℤ)
      set v' := volZ p' q'
      have hv'0 : 0 ≤ v' := volZ_nonneg hadm'.1
      have hv' : v' ≤ (2 * D : ℝ) ^ c := volZ_le hadm'
      rw [boxSum_split S f ω i, volZ_split i p q]
      -- the two error terms
      have e1 : |∑ j ∈ Finset.Ico (p i) (q i), (boxSum S f (U.U j ω) p' q' - v' * Fs (U.U j ω))|
          ≤ (D : ℝ) ^ c * (2 * D * η₁ + η₁ * D) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ =>
          le_errBox S hB hFsB hDD₀ hD1 (U.U j ω) hadm').trans ?_
        rw [← Finset.mul_sum]
        gcongr
        have hsub : ∑ j ∈ Finset.Ico (p i) (q i), errBox S s f Fs D₀ (U.U j ω) ≤
            ∑ j ∈ Finset.Ico (-(D : ℤ)) D, errBox S s f Fs D₀ (U.U j ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico hpi (hqi))
            fun j _ _ => errBox_nonneg S s f Fs D₀ _
        have h2 := hR₂ D hDR₂ (-(D : ℤ)) D (le_refl _) (by omega) (le_refl _)
        have h2' := (abs_le.1 h2).2
        push_cast at h2'
        have : ((D : ℝ) - -(D : ℝ)) * G D₀ ω ≤ 2 * D * η₁ := by nlinarith
        linarith
      have e2 : |v' * (∑ j ∈ Finset.Ico (p i) (q i), Fs (U.U j ω) - ((q i - p i : ℤ) : ℝ) * F' ω)|
          ≤ (2 * D : ℝ) ^ c * (η₁ * D) := by
        rw [abs_mul, abs_of_nonneg hv'0]
        have h1 := hR₁ D hDR₁ (p i) (q i) hpi hpqi hqi
        push_cast at h1 ⊢
        exact mul_le_mul hv' h1 (abs_nonneg _) (by positivity)
      have hsplit : ∑ j ∈ Finset.Ico (p i) (q i), boxSum S f (U.U j ω) p' q' -
          ((q i - p i : ℤ) : ℝ) * v' * F' ω =
          ∑ j ∈ Finset.Ico (p i) (q i), (boxSum S f (U.U j ω) p' q' - v' * Fs (U.U j ω)) +
            v' * (∑ j ∈ Finset.Ico (p i) (q i), Fs (U.U j ω) - ((q i - p i : ℤ) : ℝ) * F' ω) := by
        rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]; ring
      rw [hsplit, Finset.card_insert_of_notMem hi]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ (D : ℝ) ^ c * (2 * D * η₁ + η₁ * D) + (2 * D : ℝ) ^ c * (η₁ * D) := add_le_add e1 e2
        _ = (3 + 2 ^ c) * η₁ * (D : ℝ) ^ (c + 1) := by rw [mul_pow]; ring
        _ = η * (D : ℝ) ^ (c + 1) := by
            simp only [η₁]; field_simp

/-! ### Identification of the limit and the final statement -/

/-- A function invariant (a.e.) under the generators `T_{eᵢ}` is invariant under every `T_z`. -/
theorem ae_invariant_all {F : Ω → ℝ} (hF : ∀ i, ∀ᵐ ω ∂P, F (S.T (ez i) ω) = F ω)
    (z : Fin N → ℤ) : ∀ᵐ ω ∂P, F (S.T z ω) = F ω := by
  let G : AddSubgroup (Fin N → ℤ) :=
    { carrier := {z | ∀ᵐ ω ∂P, F (S.T z ω) = F ω}
      add_mem' := fun {a b} ha hb => by
        show ∀ᵐ ω ∂P, F (S.T (a + b) ω) = F ω
        filter_upwards [(S.preserving b).quasiMeasurePreserving.ae ha, hb] with ω h1 h2
        rw [← S.T_add, h1, h2]
      zero_mem' := by
        show ∀ᵐ ω ∂P, F (S.T 0 ω) = F ω
        exact Eventually.of_forall fun ω => by rw [S.T_zero]
      neg_mem' := fun {a} ha => by
        show ∀ᵐ ω ∂P, F (S.T (-a) ω) = F ω
        filter_upwards [(S.preserving (-a)).quasiMeasurePreserving.ae ha] with ω h
        rw [S.T_add, add_neg_cancel, S.T_zero] at h
        exact h.symm }
  have hgen : ∀ i, ez i ∈ G := hF
  have : z ∈ G := by
    rw [← Finset.univ_sum_single z]
    refine G.sum_mem fun i _ => ?_
    have e : Pi.single i (z i) = z i • ez i := by
      ext k; by_cases hk : k = i
      · subst hk; simp [ez]
      · simp [ez, Pi.single_apply, hk]
    rw [e]
    exact G.zsmul_mem (hgen i) (z i)
  exact this

theorem invSigma_ae_invariant {A : Set Ω} (hA : MeasurableSet[S.invSigma] A) (i : Fin N) :
    S.T (ez i) ⁻¹' A =ᵐ[P] A :=
  measure_symmDiff_eq_zero_iff.1 (hA.2 (ez i))

/-- The limit of the box averages is the conditional expectation `𝔼^𝓘 f`. -/
theorem exists_limit_eq_condExp [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∃ F : Ω → ℝ, F =ᵐ[P] P[f | S.invSigma] ∧ ∀ᵐ ω ∂P, GoodBox S Finset.univ f F ω := by
  obtain ⟨F, hFm, hFB, hFinv, hFint, hgood⟩ := mp_induction S Finset.univ f hf B hB
  have hFinv' : ∀ i, ∀ᵐ ω ∂P, F (S.T (ez i) ω) = F ω := fun i => hFinv i (Finset.mem_univ i)
  have hFmI : Measurable[S.invSigma] F := by
    refine measurable_of_Ioi fun t => ?_
    refine ⟨hFm measurableSet_Ioi, fun z => measure_symmDiff_eq_zero_iff.2 ?_⟩
    filter_upwards [ae_invariant_all S hFinv' z] with ω hω
    show (F (S.T z ω) ∈ Ioi t) = (F ω ∈ Ioi t)
    rw [hω]
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  have hFi : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hFB ω)
  refine ⟨F, ae_eq_condExp_of_forall_setIntegral_eq S.invSigma_le hfi
    (fun A _ _ => hFi.integrableOn) (fun A hA _ => ?_)
    hFmI.stronglyMeasurable.aestronglyMeasurable, hgood⟩
  exact hFint A hA.1 fun i _ => invSigma_ae_invariant S hA i

/-- **The pointwise ergodic theorem on boxes of `ℤᴺ`** (bounded functions): for a.e. `ω`, the
box sums over `[p,q) ⊆ [-D,D]ᴺ` are `|[p,q)| 𝔼^𝓘 f(ω) + o(Dᴺ)`, uniformly in the box. -/
theorem ae_boxSum_uniform [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : Fin N → ℤ, (∀ k, p k ≤ q k) →
      (∀ k, -(D : ℤ) ≤ p k ∧ q k ≤ D) →
        |boxSum S f ω p q - volZ p q * P[f | S.invSigma] ω| ≤ η * D ^ N := by
  obtain ⟨F, hFe, hgood⟩ := exists_limit_eq_condExp S hf hB
  filter_upwards [hFe, hgood] with ω h1 h2 η hη
  obtain ⟨R, hR⟩ := h2 η hη
  refine ⟨R, fun D hD p q hpq hpqD => ?_⟩
  have := hR D hD p q ⟨hpq, fun k _ => hpqD k, fun k hk => absurd (Finset.mem_univ k) hk⟩
  rwa [Finset.card_univ, Fintype.card_fin, h1] at this

end StochHomog
