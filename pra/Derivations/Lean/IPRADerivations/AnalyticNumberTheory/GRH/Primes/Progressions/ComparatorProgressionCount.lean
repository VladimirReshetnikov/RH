import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorProgressionWeights
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Foundations.InjectionCount

/-!
# Counting comparator rows in a single divisor progression

The retained prime powers are distinct. For powers congruent to one
modulo a positive divisor, the quotient of the power minus one gives
an injection into a bounded interval.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionCount

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.PTm (pred)
open LeanProofs.IPRA.Common (eq_of_eqb)
open LeanProofs.IPRA.Division (quo_mono)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open LeanProofs.IPRA.Topology.StaggeredGrids (eqb01' congrEqb')
open LeanProofs.IPRA.Foundations.InjectionCount
  (injection_count sgB inst2_sgB inst2_clB inst2_vB inst2_rowCB)
open PrimePowerCutoffTable (powerAt retainedCount retainedIndices cutoffTable cutoff_retained
  cutoff_indices_increasing cutoff_table_row shift_cutoffTable shift_retainedCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive powers of prime bases determine their bases and exponents in iPRA. -/
theorem prime_power_components {p q a b : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (ha : Γ ⊢[PRAAx] le one a) (h : Γ ⊢[PRAAx] pw p a ≐ pw q b) :
    Γ ⊢[PRAAx] (p ≐ q) ⋏ (a ≐ b) :=
  let pq := prime_eq_of_dvd hq hp.andE₁ (FactorVector.prime_dvd_pw hp
    (dvd_congr h (dvd_congr_left (pw_one p) (WeightedMangoldt.pw_dvd_pw hp.andE₁ ha))))
  .andI pq (WeightedMangoldt.pw_inj_exp hp.andE₁ (h.eqTrans (congrAp2 powF (.eqRefl b) pq.eqSymm)))

/-- The power field of a live comparator row. -/
abbrev rowPower (y i : PTm n) : PTm n :=
  sndT (entry (cutoffTable y) i)

theorem row_power_bounds (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    Γ ⊢[PRAAx] le two (rowPower y i) ⋏ le (rowPower y i) y :=
  let eq := (congrSnd (cutoff_table_row y i hi)).eqTrans (snd_pair _ _)
  let valid := cutoff_retained y i hi
  .andI (le_congr (.eqRefl _) eq.eqSymm (le_trans valid.andE₁.andE₁ (le_base_pw valid.andE₂.andE₁)))
    (le_congr eq.eqSymm (.eqRefl _) valid.andE₂.andE₂)

/-- Distinct live comparator rows cannot store the same prime power. -/
theorem row_power_separated (y i j : PTm n)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] neg (rowPower y i ≐ rowPower y j) := by
  refine .impI ?_
  let I := entry (retainedIndices y) i; let J := entry (retainedIndices y) j
  let Δ := (rowPower y i ≐ rowPower y j) :: Γ
  have hi : Δ ⊢[PRAAx] lt i (retainedCount y) := (lt_of_le_of_lt (le_of_lt hij) hj).wk
  have ve := prime_power_components (cutoff_retained y i hi).andE₁ (cutoff_retained y j hj.wk).andE₁
    (cutoff_retained y i hi).andE₂.andE₁
    (((congrSnd (cutoff_table_row y i hi)).eqTrans (snd_pair _ _)).eqSymm.eqTrans
      (Prf.hyp0.eqTrans ((congrSnd (cutoff_table_row y j hj.wk)).eqTrans (snd_pair _ _))))
  exact lt_irrefl _ _ (lt_congr
    ((div_mod (Γ := Δ) I y).andE₁.eqTrans
      ((congrAdd (congrMul (.eqRefl (succ y)) ve.andE₁) ve.andE₂).eqTrans (div_mod (Γ := Δ) J y).andE₁.eqSymm))
    (.eqRefl _) (cutoff_indices_increasing y i j hij.wk hj.wk))

/-- The residue test for the power field of a comparator row. -/
abbrev progressionBit (y r i : PTm n) : PTm n :=
  eqb (rem (monus (rowPower y i) one) r) zero

/-- Positive progression numbers are assigned zero-based quotient labels. -/
abbrev progressionLabel (y r i : PTm n) : PTm n :=
  monus (quo (monus (rowPower y i) one) r) one

/-- There are exactly this many positive quotients available at the cutoff. -/
abbrev quotientBound (y r : PTm n) : PTm n :=
  quo (monus y one) r

private theorem power_eq_quotient {a r : PTm n}
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (ha : Γ ⊢[PRAAx] le two a)
    (hdiv : Γ ⊢[PRAAx] dvd r (monus a one)) :
    Γ ⊢[PRAAx] a ≐ r * quo (monus a one) r + one :=
  (eq_add_of_le (le_trans le_one_two ha)).eqTrans
    ((congrAdd (.eqRefl _) ((div_mod_at (x := monus a one) hr).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hdiv).eqTrans (add_zero _)))).eqTrans (add_comm _ _))

private theorem quotient_positive {a r : PTm n} (ha : Γ ⊢[PRAAx] le two a)
    (he : Γ ⊢[PRAAx] a ≐ r * quo (monus a one) r + one) :
    Γ ⊢[PRAAx] quo (monus a one) r ≐ succ (monus (quo (monus a one) r) one) :=
  let Q := quo (monus a one) r
  (Prf.orE (zero_or_succ Q)
    (le_lt_absurd _ (le_congr (.eqRefl _)
      (he.wk.eqTrans ((congrAdd (mul_eq_zero_of_right Prf.hyp0) (.eqRefl one)).eqTrans (zero_add _))) ha.wk)
      (le_refl two))
    Prf.hyp0).eqTrans (congrSucc ((monus_succ Q zero).eqTrans (congrPred (monus_zero Q))).eqSymm)

/-- Every live progression row has a label below the quotient bound. -/
theorem progression_label_range (y r i : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hi : Γ ⊢[PRAAx] lt i (retainedCount y))
    (hbit : Γ ⊢[PRAAx] progressionBit y r i ≐ one) :
    Γ ⊢[PRAAx] lt (progressionLabel y r i) (quotientBound y r) :=
  let bounds := row_power_bounds y i hi
  le_congr (quotient_positive bounds.andE₁ (power_eq_quotient hr bounds.andE₁ (eq_of_eqb hbit))) (.eqRefl _)
    (quo_mono hr (Order.monus_le_of_le_add (le_congr (.eqRefl _)
      (eq_add_of_le (le_trans (le_trans le_one_two bounds.andE₁) bounds.andE₂)) bounds.andE₂)))

/-- Two different live progression rows have different quotient labels. -/
theorem progression_label_separated (y r i j : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (retainedCount y))
    (hbitᵢ : Γ ⊢[PRAAx] progressionBit y r i ≐ one)
    (hbitⱼ : Γ ⊢[PRAAx] progressionBit y r j ≐ one) :
    Γ ⊢[PRAAx] neg (progressionLabel y r i ≐ progressionLabel y r j) := by
  have ha := (row_power_bounds y i (lt_of_le_of_lt (le_of_lt hij) hj)).andE₁
  have hb := (row_power_bounds y j hj).andE₁
  have ea := power_eq_quotient hr ha (eq_of_eqb hbitᵢ); have eb := power_eq_quotient hr hb (eq_of_eqb hbitⱼ)
  exact .impI (.impE (row_power_separated y i j hij hj).wk
    (ea.wk.eqTrans ((congrAdd (congrMul (.eqRefl r)
      ((quotient_positive ha ea).wk.eqTrans ((congrSucc Prf.hyp0).eqTrans (quotient_positive hb eb).wk.eqSymm)))
      (.eqRefl one)).eqTrans eb.wk.eqSymm)))

private def bitBody : PTm 2 :=
  eqb (rem (monus (sndT (entry (fstT (var 1)) (var 0))) one) (sndT (var 1))) zero

private def labelBody : PTm 2 :=
  monus (quo (monus (sndT (entry (fstT (var 1)) (var 0))) one) (sndT (var 1))) one

private theorem bit_body_at (i y r : PTm n) :
    Γ ⊢[PRAAx] inst2 bitBody i (pairT (cutoffTable y) r) ≐ progressionBit y r i := by
  simp only [bitBody, inst2, subst_eqb, rem, subst_ap2, PTm.subst_monus, subst_sndT, subst_entry,
    subst_fstT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (eqb (rem (monus (sndT (entry (var 0) (var 1))) one) (var 2)) zero : PTm 3)
    with [fst_pair _ _, .eqRefl i, snd_pair _ _]

private theorem label_body_at (i y r : PTm n) :
    Γ ⊢[PRAAx] inst2 labelBody i (pairT (cutoffTable y) r) ≐ progressionLabel y r i := by
  simp only [labelBody, inst2, quo, subst_ap2, PTm.subst_monus, subst_sndT,
    subst_entry, subst_fstT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monus (quo (monus (sndT (entry (var 0) (var 1))) one) (var 2)) one : PTm 3)
    with [fst_pair _ _, .eqRefl i, snd_pair _ _]

private theorem shift_quotientBound (y r : PTm n) :
    Syn.shift (quotientBound y r) = quotientBound (Syn.shift y) (Syn.shift r) := by
  simp [quotientBound, Syn.shift]

private theorem bit_cases (y r i : PTm n) :
    Γ ⊢[PRAAx] (progressionBit y r i ≐ zero) ⋎ (progressionBit y r i ≐ one) :=
  eqb01' _ _

private theorem collision_zero (y r i j : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] sg (progressionBit y r i) * sg (progressionBit y r j) *
      eqb (progressionLabel y r i) (progressionLabel y r j) ≐ zero :=
  .orE (bit_cases y r i) (mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero)))
    (.orE (bit_cases y r j) (mul_eq_zero_of_left (mul_eq_zero_of_right ((Common.congrSg Prf.hyp0).eqTrans sg_zero)))
      (mul_eq_zero_of_right (eqb_of_ne (progression_label_separated y r i j hr.wk.wk hij.wk.wk hj.wk.wk Prf.hyp1 Prf.hyp0))))

private theorem range_violation_zero (y r i : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    Γ ⊢[PRAAx] sg (progressionBit y r i) *
      monus one (monus (quotientBound y r) (progressionLabel y r i)) ≐ zero :=
  .orE (bit_cases y r i) (mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
    (mul_eq_zero_of_right (Common.one_le_monus_of_lt _ _ (progression_label_range y r i hr.wk hi.wk Prf.hyp0)))

/-- The number of actual comparator rows in one divisor progression. -/
def progressionCount (y r : PTm n) : PTm n :=
  ap2 (sumF (sgB bitBody)) (retainedCount y) (pairT (cutoffTable y) r)

private theorem progression_count_cell (y r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sgB bitBody) i (pairT (cutoffTable y) r) ≐ progressionBit y r i := by
  rw [inst2_sgB]
  exact (Common.congrSg (bit_body_at i y r)).eqTrans (.orE (bit_cases y r i)
    (((Common.congrSg Prf.hyp0).eqTrans sg_zero).eqTrans Prf.hyp0.eqSymm)
    (((Common.congrSg Prf.hyp0).eqTrans (sg_succ zero)).eqTrans Prf.hyp0.eqSymm))

/-- The actual comparator's number of retained powers congruent to one
modulo a positive divisor is at most the number of eligible integers. -/
theorem progression_count_le (y r : PTm n) (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) :
    Γ ⊢[PRAAx] le (progressionCount y r) (quotientBound y r) := by
  unfold progressionCount
  refine injection_count bitBody labelBody ?_ ?_
  · refine (sum_congr_bounded _ (zero : PTm 2) _ zero _ (.allI (.impI ?_))).eqTrans (sum_zeroB _ _)
    rw [inst2_rowCB, shift_pairT, shift_cutoffTable,
      show inst2 (zero : PTm 2) (var 0 : PTm (n + 1)) (Syn.shift zero) = zero by simp [inst2]]
    refine (sum_congr_bounded _ (zero : PTm 2) _ zero _ (.allI (.impI ?_))).eqTrans (sum_zeroB _ _)
    simp only [inst2_clB, shift_pairT, shift_cutoffTable]
    rw [show inst2 (zero : PTm 2) (var 0 : PTm (n + 1 + 1)) (Syn.shift zero) = zero by simp [inst2]]
    let Y := Syn.shift (Syn.shift y); let R := Syn.shift (Syn.shift r)
    let i : PTm (n + 1 + 1) := var 0; let j : PTm (n + 1 + 1) := var 1
    let Δ := lt i j :: (lt (var 0) (Syn.shift (retainedCount y)) :: Γ.map Fm.shift).map Fm.shift
    let x := pairT (cutoffTable Y) R
    have sy : Δ ⊢[PRAAx] sndT (pairT j x) ≐ x := snd_pair _ _
    have sj : Δ ⊢[PRAAx] fstT (pairT j x) ≐ j := fst_pair _ _
    have hj : Δ ⊢[PRAAx] lt j (retainedCount Y) := by
      rw [show retainedCount Y = Syn.shift (Syn.shift (retainedCount y)) by rw [shift_retainedCount, shift_retainedCount]]
      exact (Order.shift_lt (Prf.hyp0 :
        lt (var 0) (Syn.shift (retainedCount y)) :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (retainedCount y)))).wk
    exact (congrMul (congrMul (Common.congrSg ((congrInst2 bitBody (.eqRefl i) sy).eqTrans (bit_body_at i Y R)))
        (Common.congrSg ((congrInst2 bitBody sj sy).eqTrans (bit_body_at j Y R))))
      (congrEqb' ((congrInst2 labelBody (.eqRefl i) sy).eqTrans (label_body_at i Y R))
        ((congrInst2 labelBody sj sy).eqTrans (label_body_at j Y R)))).eqTrans
      (collision_zero Y R i j (Common.pos_shift (Common.pos_shift hr).wk).wk Prf.hyp0 hj)
  · refine (sum_congr_bounded _ (zero : PTm 2) _ zero _ (.allI (.impI ?_))).eqTrans (sum_zeroB _ _)
    simp only [inst2_vB, shift_pairT, shift_cutoffTable, shift_quotientBound]
    rw [show inst2 (zero : PTm 2) (var 0 : PTm (n + 1)) (Syn.shift zero) = zero by simp [inst2]]
    let Y := Syn.shift y; let R := Syn.shift r; let i : PTm (n + 1) := var 0
    let Δ := lt i (Syn.shift (retainedCount y)) :: Γ.map Fm.shift
    let x := pairT (cutoffTable Y) R; let q := quotientBound Y R
    have sx : Δ ⊢[PRAAx] sndT (pairT q x) ≐ x := snd_pair _ _
    have hi : Δ ⊢[PRAAx] lt i (retainedCount Y) := by rw [← shift_retainedCount]; exact Prf.hyp0
    exact (congrMul (Common.congrSg ((congrInst2 bitBody (.eqRefl i) sx).eqTrans (bit_body_at i Y R)))
        (congrMonus (.eqRefl _) (congrMonus (fst_pair q x) ((congrInst2 labelBody (.eqRefl i) sx).eqTrans (label_body_at i Y R))))).eqTrans
      (range_violation_zero Y R i (Common.pos_shift hr).wk hi)

private def scaledCountBody : PTm 2 :=
  fstT (var 1) * Syn.subst ![var 0, sndT (var 1)] (sgB bitBody)

private theorem scaled_count_body_at (i K y r : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledCountBody i (pairT K (pairT (cutoffTable y) r)) ≐
      K * inst2 (sgB bitBody) i (pairT (cutoffTable y) r) := by
  rw [show inst2 scaledCountBody i (pairT K (pairT (cutoffTable y) r)) =
      fstT (pairT K (pairT (cutoffTable y) r)) * inst2 (sgB bitBody) i (sndT (pairT K (pairT (cutoffTable y) r))) by
    simp [scaledCountBody, inst2, subst_reindex2]]
  exact congrMul (fst_pair _ _) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

private theorem row_base_le_cutoff (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    Γ ⊢[PRAAx] le (fstT (entry (cutoffTable y) i)) y :=
  let valid := cutoff_retained y i hi
  le_congr ((congrFst (cutoff_table_row y i hi)).eqTrans (fst_pair _ _)).eqSymm (.eqRefl _)
    (le_trans (le_base_pw valid.andE₂.andE₁) valid.andE₂.andE₂)

private theorem dyadic_weight_le (p D X : PTm n) (hp : Γ ⊢[PRAAx] le p X) :
    Γ ⊢[PRAAx] le (blog (pw p D)) (succ (blog X) * D) :=
  blog_le_of_le_pw (le_congr (.eqRefl _) (pw_pow two (succ (blog X)) D)
    (pw_le_pw D (le_trans hp (le_of_lt (lt_blog_all X)))))

/-- Weight the bounded progression count by a uniform dyadic logarithm bound. -/
theorem progression_weight_le (D y r X : PTm n)
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hyX : Γ ⊢[PRAAx] le y X) :
    Γ ⊢[PRAAx] le (ComparatorProgressionWeights.progressionWeight D y r)
      ((succ (blog X) * D) * quotientBound y r) := by
  let K := succ (blog X) * D; let x := pairT (cutoffTable y) r
  have hK : Syn.shift K = succ (blog (Syn.shift X)) * Syn.shift D := by simp [K, Syn.shift, blog]
  have hc := sum_scale_bounded (Γ := Γ) scaledCountBody (sgB bitBody) (retainedCount y) K x (pairT K x)
    (.allI (.impI (by simp only [x, shift_pairT, shift_cutoffTable]; exact scaled_count_body_at _ _ _ _)))
  have hle : Γ ⊢[PRAAx] le (ComparatorProgressionWeights.progressionWeight D y r)
      (ap2 (sumF scaledCountBody) (retainedCount y) (pairT K x)) := by
    refine sum_le_params ComparatorProgressionWeights.progressionBody scaledCountBody
      (pairT D x) (pairT K x) (retainedCount y) (.allI (.impI ?_))
    simp only [x, shift_pairT, shift_cutoffTable, hK]
    let Y := Syn.shift y; let R := Syn.shift r; let X' := Syn.shift X; let D' := Syn.shift D
    let i : PTm (n + 1) := var 0; let Δ := lt i (Syn.shift (retainedCount y)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (retainedCount Y) := by rw [← shift_retainedCount]; exact Prf.hyp0
    exact le_congr (ComparatorProgressionWeights.progression_body_at (Γ := Δ) i D' (cutoffTable Y) R).eqSymm
      ((scaled_count_body_at (Γ := Δ) i (succ (blog X') * D') Y R).eqTrans
        (congrMul (.eqRefl _) (progression_count_cell Y R i))).eqSymm
      (mul_le_mul_right _ (dyadic_weight_le _ _ _ (le_trans (row_base_le_cutoff Y i hi) (Order.shift_le hyX).wk)))
  exact le_trans (le_congr (.eqRefl _) hc hle) (mul_le_mul_left K (progression_count_le y r hr))

/-- For a divisor past the square-root cutoff, both signed comparisons
follow from counting alone. -/
theorem progression_gap_of_isqrt_lt (D y r : PTm n)
    (hr : Γ ⊢[PRAAx] lt (isqrt y) r) :
    Γ ⊢[PRAAx] ComparatorProgressionWeights.progressionFloorGap D y r
      ((two * succ (isqrt y)) * (succ (blog (two * y)) * D)) := by
  let s := succ (isqrt y); let X := two * y; let K := succ (blog X) * D; let C := (two * s) * K
  have hr₀ := Common.pos_of_one_le (le_trans (Order.succ_le_succ (zero_le _)) hr)
  have e := (succ_eq_add_one (Γ := Γ) (isqrt y)).eqSymm
  have hsq : Γ ⊢[PRAAx] lt y (s * s) := lt_congr (.eqRefl _) (congrMul e e) (lt_isqrt_succ_sq y)
  have lo := le_trans (progression_weight_le D y r X hr₀ (le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y le_one_two)))
    (mul_le_mul_left K (le_of_lt (Division.quo_lt_of_lt_mul hr₀
      (lt_of_le_of_lt (Common.monus_le_self _ _) (lt_of_lt_of_le hsq (mul_le_mul_right s hr))))))
  have hi := le_trans (progression_weight_le D X r X hr₀ (le_refl X))
    (mul_le_mul_left K (le_of_lt (Division.quo_lt_of_lt_mul hr₀ (lt_of_le_of_lt (Common.monus_le_self _ _)
      (lt_of_lt_of_le (lt_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two * (s * s) ≐ s * (two * s))
        (Order.mul_lt_mul_left le_one_two hsq)) (mul_le_mul_right (two * s) hr))))))
  exact .andI (le_trans (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring) hi) (le_add_left C _))
    (le_trans (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring) (mul_le_mul_left two lo)) (le_add_left C _))

private theorem report_progression_gap_of_isqrt_lt (D y r : PTm n)
    (hr : Γ ⊢[PRAAx] lt (isqrt y) r) :
    let b := succ (blog (two * y))
    Γ ⊢[PRAAx] ComparatorProgressionWeights.progressionFloorGap D y r
      (num 45501 * succ (isqrt y) * (b * b) * D) := by
  let s := succ (isqrt y); let b := succ (blog (two * y)); let C := num 45501 * s * (b * b) * D
  have hC : Γ ⊢[PRAAx] le ((two * s) * (b * D)) C := le_congr (.eqRefl _) (by dsimp only [C, b]; ipra_ring)
    (Common.mul_le_mul (mul_le_mul_right s (le_of_eq_add (d := num 45499) (by ipra_ring) : Γ ⊢[PRAAx] le two (num 45501)))
      (mul_le_mul_right D (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b (Order.succ_le_succ (zero_le (blog (two * y))))))))
  have h := progression_gap_of_isqrt_lt D y r hr
  exact .andI (le_trans h.andE₁ (add_le_add_left _ hC)) (le_trans h.andE₂ (add_le_add_left _ hC))

open ComparatorProgressionWeights (progressionFloorGap progressionFloorAllowance)
open ComparatorDyadicWeights (comparatorWeightPrecision)

/-- The GRH receiver needs progression estimates only for divisors
at most the square root of the first cutoff. -/
theorem grh_of_comparator_small_divisor_gaps
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) (Syn.shift (degreeTm (var 1))) ⟶
        le (var 0) (isqrt (Syn.shift (cutoffTm (var 0)))) ⟶
        progressionFloorGap (Syn.shift comparatorWeightPrecision) (Syn.shift (cutoffTm (var 0))) (var 0)
          (Syn.shift (progressionFloorAllowance (var 0))))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  refine ComparatorProgressionWeights.grh_of_comparator_progression_gaps (.impI (.allI (.impI ?_)))
  let Y := Syn.shift (cutoffTm (var 0 : PTm 2)); let D := Syn.shift comparatorWeightPrecision; let r : PTm 3 := var 0
  refine .orE (lt_or_le (isqrt Y) r) ?_ (.impE (.impE (Prf.impE h.wk Prf.hyp0).allOpen.wk.wk Prf.hyp1) Prf.hyp0)
  rw [show Syn.shift (progressionFloorAllowance (var 0 : PTm 2)) =
      num 45501 * succ (isqrt Y) * (succ (blog (two * Y)) * succ (blog (two * Y))) * D by
    simp [progressionFloorAllowance, Y, D, Syn.shift, isqrt, blog]; rfl]
  exact report_progression_gap_of_isqrt_lt D Y r Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComparatorProgressionCount
