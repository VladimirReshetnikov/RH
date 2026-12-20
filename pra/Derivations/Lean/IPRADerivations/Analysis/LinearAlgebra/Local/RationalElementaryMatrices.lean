import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-!
# Elementary Rational Matrices (`swapMat`, `rowElimMat`, `colElimMat`, Frobenius)

General-purpose IPRA formalization of elementary permutation and elimination
matrices, their left and right multiplication actions on rectangular rational
matrices, `p`-integrality, and `p`-local unimodularity (`unimodular`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalElementaryMatrices

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq subtract_self multiply_zero_right
  add_rationalEq_congr rationalEq_add_congr multiply_eq_zero_left multiply_eq_zero_right
  rationalEq_add_zero_right rationalEq_multiply_one_left rationalEq_multiply_one_right)
open RationalArithmetic (add multiply negative)
open RationalAlgebra (add_congr multiply_congr add_commutative)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rationalEq_neg_add_self (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (negative a) a) scalarZero :=
  rationalEq_of_eq ((add_commutative (negative a) a).eqTrans (subtract_self a))

/-! ## Products with one or two supported entries

To read one entry of a product, it suffices to know the support of the
corresponding row of the left factor, or column of the right factor.
The copy and addition rules allow a rectangular change of coordinates.
-/

/-- A unit row copies row `a` of the right factor. -/
theorem matMul_copy_row {A B M K N i j a : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] lt a K)
    (hit : Γ ⊢[PRAAx] cell A i a ≐ scalarOne)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) (cell B a j) := by
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell_single hi hj ha ?_).eqTrans
    (multiply_congr hit (.eqRefl _)))) (rationalEq_multiply_one_left _)
  ipra_enter [hk, hne]
  exact multiply_eq_zero_left (rationalEq_of_eq ((off.allOpen.wk.wk.impE hk).impE hne))

/-- A unit column copies column `a` of the left factor. -/
theorem matMul_copy_col {A B M K N i j a : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] lt a K)
    (hit : Γ ⊢[PRAAx] cell B a j ≐ scalarOne)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      cell (Syn.shift B) (var 0) (Syn.shift j) ≐ scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) (cell A i a) := by
  refine rationalEq_trans (rationalEq_of_eq ((matMul_cell_single hi hj ha ?_).eqTrans
    (multiply_congr (.eqRefl _) hit))) (rationalEq_multiply_one_right _)
  ipra_enter [hk, hne]
  exact multiply_eq_zero_right (rationalEq_of_eq ((off.allOpen.wk.wk.impE hk).impE hne))

/-- A row supported on `a, b` with entries `1, c` forms row `a` plus `c` times row `b`. -/
theorem matMul_add_row {A B M K N i j a b c : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] lt a K) (hb : Γ ⊢[PRAAx] lt b K) (hne : Γ ⊢[PRAAx] neg (a ≐ b))
    (unitAt : Γ ⊢[PRAAx] cell A i a ≐ scalarOne) (coef : Γ ⊢[PRAAx] cell A i b ≐ c)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      neg (var 0 ≐ Syn.shift b) ⟶ cell (Syn.shift A) (Syn.shift i) (var 0) ≐ scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) (add (cell B a j) (multiply c (cell B b j))) := by
  refine rationalEq_trans (matMul_cell_pair hi hj ha hb hne ?_) ?_
  · ipra_enter [hk, hka, hkb]
    exact multiply_eq_zero_left (rationalEq_of_eq (((off.allOpen.wk.wk.wk.impE hk).impE hka).impE hkb))
  · exact rationalEq_add_congr
      (rationalEq_trans (rationalEq_of_eq (multiply_congr unitAt (.eqRefl _))) (rationalEq_multiply_one_left _))
      (rationalEq_of_eq (multiply_congr coef (.eqRefl _)))

/-- The corresponding column action multiplies the coefficient on the right. -/
theorem matMul_add_col {A B M K N i j a b c : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] lt a K) (hb : Γ ⊢[PRAAx] lt b K) (hne : Γ ⊢[PRAAx] neg (a ≐ b))
    (unitAt : Γ ⊢[PRAAx] cell B a j ≐ scalarOne) (coef : Γ ⊢[PRAAx] cell B b j ≐ c)
    (off : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift a) ⟶
      neg (var 0 ≐ Syn.shift b) ⟶ cell (Syn.shift B) (var 0) (Syn.shift j) ≐ scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B M K N) i j) (add (cell A i a) (multiply (cell A i b) c)) := by
  refine rationalEq_trans (matMul_cell_pair hi hj ha hb hne ?_) ?_
  · ipra_enter [hk, hka, hkb]
    exact multiply_eq_zero_right (rationalEq_of_eq (((off.allOpen.wk.wk.wk.impE hk).impE hka).impE hkb))
  · exact rationalEq_add_congr
      (rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) unitAt)) (rationalEq_multiply_one_right _))
      (rationalEq_of_eq (multiply_congr (.eqRefl _) coef))

/-! ## Section 1: Swap Indices and Permutation Matrices -/

def swapIdx (r s i : PTm n) : PTm n :=
  condVal (isEq i r) s (condVal (isEq i s) r i)

ipra_subst swapIdx

theorem swapIdx_congr {r r' s s' i i' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r')
    (hs : Γ ⊢[PRAAx] s ≐ s') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] swapIdx r s i ≐ swapIdx r' s' i' := by
  ipra_congr (swapIdx (var 0) (var 1) (var 2) : PTm 3) with [hr, hs, hi]

theorem swapIdx_r (r s i : PTm n) (h : Γ ⊢[PRAAx] i ≐ r) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ s :=
  condVal_one (isEq_of_eq h)

theorem swapIdx_s (r s i : PTm n) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) (h : Γ ⊢[PRAAx] i ≐ s) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ r :=
  (condVal_zero (isEq_of_ne hne)).eqTrans (condVal_one (isEq_of_eq h))

theorem swapIdx_other (r s i : PTm n) (h1 : Γ ⊢[PRAAx] neg (i ≐ r))
    (h2 : Γ ⊢[PRAAx] neg (i ≐ s)) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ i :=
  (condVal_zero (isEq_of_ne h1)).eqTrans (condVal_zero (isEq_of_ne h2))

theorem swapIdx_lt (r s i m : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (swapIdx r s i) m := by
  refine .orE (eq_or_ne i r) ?_ ?_
  · exact lt_congr (swapIdx_r r s i Prf.hyp0).eqSymm (.eqRefl m) hs.wk
  · refine .orE (eq_or_ne i s) ?_ ?_
    · exact lt_congr (swapIdx_s r s i Prf.hyp1 Prf.hyp0).eqSymm (.eqRefl m) hr.wk.wk
    · exact lt_congr (swapIdx_other r s i Prf.hyp1 Prf.hyp0).eqSymm (.eqRefl m) hi.wk.wk

theorem swapIdx_invol (r s i : PTm n) :
    Γ ⊢[PRAAx] swapIdx r s (swapIdx r s i) ≐ i := by
  refine .orE (eq_or_ne i r) ?_ ?_
  · have e1 : ((i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ s := swapIdx_r r s i Prf.hyp0
    refine .orE (eq_or_ne s r) ?_ ?_
    · exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1.wk).eqTrans
        ((swapIdx_r r s s Prf.hyp0).eqTrans (Prf.hyp0.eqTrans Prf.hyp1.eqSymm))
    · exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1.wk).eqTrans
        ((swapIdx_s r s s Prf.hyp0 (.eqRefl s)).eqTrans Prf.hyp1.eqSymm)
  · refine .orE (eq_or_ne i s) ?_ ?_
    · have e1 : ((i ≐ s) :: neg (i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ r :=
        swapIdx_s r s i Prf.hyp1 Prf.hyp0
      exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1).eqTrans
        ((swapIdx_r r s r (.eqRefl r)).eqTrans Prf.hyp0.eqSymm)
    · have e1 : (neg (i ≐ s) :: neg (i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ i :=
        swapIdx_other r s i Prf.hyp1 Prf.hyp0
      exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1).eqTrans
        (swapIdx_other r s i Prf.hyp1 Prf.hyp0)

private def swapBody : PTm 3 :=
  condVal (isEq (swapIdx (fstT (var 2)) (sndT (var 2)) (var 0)) (var 1)) scalarOne scalarZero

def swapMat (m r s : PTm n) : PTm n := table swapBody m m (pairT r s)

ipra_subst swapMat [subst_table, subst_pairT]

theorem swapMat_at (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ condVal (isEq (swapIdx r s i) j) scalarOne scalarZero := by
  refine (table_lookup swapBody m m (pairT r s) i j hi hj).eqTrans ?_
  simp only [swapBody, inst3, subst_condVal, subst_isEq, subst_swapIdx, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (isEq_congr (swapIdx_congr (fst_pair r s) (snd_pair r s) (.eqRefl i)) (.eqRefl j))
    (.eqRefl _) (.eqRefl _)

theorem swapMat_hit (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (he : Γ ⊢[PRAAx] swapIdx r s i ≐ j) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ scalarOne :=
  (swapMat_at m r s i j hi hj).eqTrans (condVal_one (isEq_of_eq he))

theorem swapMat_miss (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (swapIdx r s i ≐ j)) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ scalarZero :=
  (swapMat_at m r s i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))

theorem integralRect_swapMat (p m r s : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] integralRect p (swapMat m r s) m m := by
  refine integralRect_intro p (swapMat m r s) m m ?_
  simp only [Syn.shift, subst_swapMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  refine .orE (eq_or_ne (swapIdx r₂ s₂ (var 1)) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (swapMat_hit m₂ r₂ s₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · exact integral_congr (.eqRefl p₂)
      (swapMat_miss m₂ r₂ s₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_zero p₂ hp₂.wk)

theorem matMul_swap_left (A M N r s i j : PTm n) (hr : Γ ⊢[PRAAx] lt r M)
    (hs : Γ ⊢[PRAAx] lt s M) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (swapMat M r s) A M M N) i j) (cell A (swapIdx r s i) j) := by
  have hc := swapIdx_lt r s i M hr hs hi
  refine matMul_copy_row hi hj hc (swapMat_hit _ _ _ _ _ hi hc (.eqRefl _)) ?_
  ipra_enter [hk, hne] with [hi] using [subst_swapMat, subst_swapIdx]
  exact swapMat_miss _ _ _ _ _ hi hk (Order.ne_symm hne)

theorem matMul_swap_right (A M N r s i j : PTm n) (hr : Γ ⊢[PRAAx] lt r N)
    (hs : Γ ⊢[PRAAx] lt s N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (swapMat N r s) M N N) i j) (cell A i (swapIdx r s j)) := by
  have hc := swapIdx_lt r s j N hr hs hj
  refine matMul_copy_col hi hj hc (swapMat_hit _ _ _ _ _ hc hj (swapIdx_invol _ _ _)) ?_
  ipra_enter [hk, hne] with [hj] using [subst_swapMat, subst_swapIdx]
  refine swapMat_miss _ _ _ _ _ hk hj (.impI (hne.wk.impE ?_))
  exact (swapIdx_invol _ _ _).eqSymm.eqTrans (swapIdx_congr (.eqRefl _) (.eqRefl _) Prf.hyp0)

theorem unimodular_swap (p m r s : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] unimodular p (swapMat m r s) (swapMat m r s) m := by
  have hmul : Γ ⊢[PRAAx] matEq (matMul (swapMat m r s) (swapMat m r s) m m m) (identityMat m) m m := by
    refine matEq_intro _ _ _ _ ?_
    simp only [Syn.shift, subst_matMul, subst_swapMat, subst_identityMat]
    let m₂ := Syn.shift (Syn.shift m)
    let r₂ := Syn.shift (Syn.shift r)
    let s₂ := Syn.shift (Syn.shift s)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr₂ : Δ ⊢[PRAAx] lt r₂ m₂ := by
      simpa only [Δ, r₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
        Syn.shift] using hr.shift.shift.wk.wk
    have hs₂ : Δ ⊢[PRAAx] lt s₂ m₂ := by
      simpa only [Δ, s₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
        Syn.shift] using hs.shift.shift.wk.wk
    have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have hsw : Δ ⊢[PRAAx] rationalEq (cell (matMul (swapMat m₂ r₂ s₂) (swapMat m₂ r₂ s₂) m₂ m₂ m₂)
        (var 1) (var 0)) (cell (swapMat m₂ r₂ s₂) (swapIdx r₂ s₂ (var 1)) (var 0)) :=
      matMul_swap_left (swapMat m₂ r₂ s₂) m₂ m₂ r₂ s₂ (var 1) (var 0) hr₂ hs₂ hi hj
    have hc : Δ ⊢[PRAAx] lt (swapIdx r₂ s₂ (var 1)) m₂ := swapIdx_lt r₂ s₂ (var 1) m₂ hr₂ hs₂ hi
    have eqc : Δ ⊢[PRAAx] cell (swapMat m₂ r₂ s₂) (swapIdx r₂ s₂ (var 1)) (var 0) ≐
        cell (identityMat m₂) (var 1) (var 0) :=
      (swapMat_at m₂ r₂ s₂ (swapIdx r₂ s₂ (var 1)) (var 0) hc hj).eqTrans
        ((condVal_congr (isEq_congr (swapIdx_invol r₂ s₂ (var 1)) (.eqRefl (var 0)))
          (.eqRefl _) (.eqRefl _)).eqTrans (identityMat_at m₂ (var 1) (var 0) hi hj).eqSymm)
    exact rationalEq_trans hsw (rationalEq_of_eq eqc)
  exact .andI (integralRect_swapMat p m r s hp)
    (.andI (integralRect_swapMat p m r s hp) (.andI hmul hmul))

/-! ## Section 2: Elementary Row and Column Elimination Matrices -/

private def rowElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isEq (var 0) (fstT (var 2)) * isEq (var 1) (fstT (sndT (var 2))))
      (sndT (sndT (var 2))) scalarZero)

def rowElimMat (m dst src c : PTm n) : PTm n :=
  table rowElimBody m m (pairT dst (pairT src c))

ipra_subst rowElimMat [subst_table, subst_pairT]

theorem rowElimMat_at (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐
      condVal (isEq i j) scalarOne (condVal (isEq i dst * isEq j src) c scalarZero) := by
  refine (table_lookup rowElimBody m m (pairT dst (pairT src c)) i j hi hj).eqTrans ?_
  simp only [rowElimBody, inst3, subst_condVal, subst_isEq, PTm.subst_mul, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hd : Γ ⊢[PRAAx] fstT (pairT dst (pairT src c)) ≐ dst := fst_pair _ _
  have hs := (snd_pair (Γ := Γ) dst (pairT src c)).fstE
  have hc := (snd_pair (Γ := Γ) dst (pairT src c)).sndE
  exact condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr (congrMul (isEq_congr (.eqRefl i) hd) (isEq_congr (.eqRefl j) hs)) hc (.eqRefl _))

theorem rowElimMat_diag (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ scalarOne :=
  (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem rowElimMat_off_hit (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hid : Γ ⊢[PRAAx] i ≐ dst) (hjs : Γ ⊢[PRAAx] j ≐ src) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ c := by
  have b0 := (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isEq i dst * isEq j src ≐ one :=
    (congrMul (isEq_of_eq hid) (isEq_of_eq hjs)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem rowElimMat_off_miss (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] neg (i ≐ dst) ⋎ neg (j ≐ src)) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ scalarZero := by
  have b0 := (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZero : Γ ⊢[PRAAx] isEq i dst * isEq j src ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isEq_of_ne Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
  exact b0.eqTrans (condVal_zero bZero)

theorem integralRect_rowElimMat (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] integralRect p (rowElimMat m dst src c) m m := by
  refine integralRect_intro p (rowElimMat m dst src c) m m ?_
  simp only [Syn.shift, subst_rowElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let d₂ := Syn.shift (Syn.shift dst)
  let s₂ := Syn.shift (Syn.shift src)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] integral p₂ c₂ := by
    simpa only [Δ, p₂, c₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integral, Syn.shift] using hc.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (rowElimMat_diag m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 1) d₂) ?_ ?_
    · refine .orE (eq_or_ne (var 0) s₂) ?_ ?_
      · exact integral_congr (.eqRefl p₂)
          (rowElimMat_off_hit m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk Prf.hyp1 Prf.hyp0).eqSymm hc₂.wk.wk.wk
      · exact integral_congr (.eqRefl p₂)
          (rowElimMat_off_miss m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)
    · exact integral_congr (.eqRefl p₂)
        (rowElimMat_off_miss m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)

theorem matMul_rowElim_left_hit (A M N dst src c i j : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst M) (hsrc : Γ ⊢[PRAAx] lt src M)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hid : Γ ⊢[PRAAx] i ≐ dst) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rowElimMat M dst src c) A M M N) i j)
      (add (cell A dst j) (multiply c (cell A src j))) := by
  have his : Γ ⊢[PRAAx] neg (i ≐ src) := .impI (hne.wk.impE (hid.wk.eqSymm.eqTrans Prf.hyp0))
  refine matMul_add_row hi hj hdst hsrc hne (rowElimMat_diag _ _ _ _ _ _ hi hdst hid)
    (rowElimMat_off_hit _ _ _ _ _ _ hi hsrc his hid (.eqRefl _)) ?_
  ipra_enter [hk, hkd, hks] with [hi, hid] using [subst_rowElimMat, Fm.subst_eq]
  exact rowElimMat_off_miss _ _ _ _ _ _ hi hk
    (.impI (hkd.wk.impE (Prf.hyp0.eqSymm.eqTrans hid.wk))) (.orI₂ hks)

theorem matMul_rowElim_left_miss (A M N dst src c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hnid : Γ ⊢[PRAAx] neg (i ≐ dst)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rowElimMat M dst src c) A M M N) i j) (cell A i j) := by
  refine matMul_copy_row hi hj hi (rowElimMat_diag _ _ _ _ _ _ hi hi (.eqRefl _)) ?_
  ipra_enter [hk, hne] with [hi, hnid] using [subst_rowElimMat, subst_neg, Fm.subst_eq]
  exact rowElimMat_off_miss _ _ _ _ _ _ hi hk (Order.ne_symm hne) (.orI₁ hnid)

def colElimMat (m dst src c : PTm n) : PTm n := rowElimMat m src dst c

ipra_subst colElimMat [subst_rowElimMat]

theorem matMul_colElim_right_hit (A M N dst src c i j : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst N) (hsrc : Γ ⊢[PRAAx] lt src N)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hjd : Γ ⊢[PRAAx] j ≐ dst) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (colElimMat N dst src c) M N N) i j)
      (add (cell A i dst) (multiply (cell A i src) c)) := by
  unfold colElimMat
  have hsj : Γ ⊢[PRAAx] neg (src ≐ j) := .impI (hne.wk.impE (hjd.wk.eqSymm.eqTrans Prf.hyp0.eqSymm))
  refine matMul_add_col hi hj hdst hsrc hne (rowElimMat_diag _ _ _ _ _ _ hdst hj hjd.eqSymm)
    (rowElimMat_off_hit _ _ _ _ _ _ hsrc hj hsj (.eqRefl _) hjd) ?_
  ipra_enter [hk, hkd, hks] with [hj, hjd] using [subst_rowElimMat, Fm.subst_eq]
  exact rowElimMat_off_miss _ _ _ _ _ _ hk hj
    (.impI (hkd.wk.impE (Prf.hyp0.eqTrans hjd.wk))) (.orI₁ hks)

theorem matMul_colElim_right_miss (A M N dst src c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hnjd : Γ ⊢[PRAAx] neg (j ≐ dst)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (colElimMat N dst src c) M N N) i j) (cell A i j) := by
  unfold colElimMat
  refine matMul_copy_col hi hj hj (rowElimMat_diag _ _ _ _ _ _ hj hj (.eqRefl _)) ?_
  ipra_enter [hk, hne] with [hj, hnjd] using [subst_rowElimMat, subst_neg, Fm.subst_eq]
  exact rowElimMat_off_miss _ _ _ _ _ _ hk hj hne (.orI₂ hnjd)

/-- Check a proposed identity entry by splitting on equality of its indices. -/
theorem identity_cell_of_cases {A m i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (diag : ((i ≐ j) :: Γ) ⊢[PRAAx] cell A i j ≐ scalarOne)
    (off : (neg (i ≐ j) :: Γ) ⊢[PRAAx] cell A i j ≐ scalarZero) :
    Γ ⊢[PRAAx] cell A i j ≐ cell (identityMat m) i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact diag.eqTrans (identityMat_diag _ _ _ hi.wk hj.wk Prf.hyp0).eqSymm
  · exact off.eqTrans (identityMat_off _ _ _ hi.wk hj.wk Prf.hyp0).eqSymm

/-- Adding `c` times a unit vector cancels its opposite `d` at the pivot
and preserves all other entries. This applies to both row and column operations. -/
theorem shear_cancel_at (j k d : PTm n) {x y c z : PTm n}
    (opposite : Γ ⊢[PRAAx] rationalEq (add d c) scalarZero)
    (hit : ((j ≐ k) :: Γ) ⊢[PRAAx] x ≐ d)
    (pivot : ((j ≐ k) :: Γ) ⊢[PRAAx] y ≐ scalarOne)
    (target : ((j ≐ k) :: Γ) ⊢[PRAAx] z ≐ scalarZero)
    (rest : (neg (j ≐ k) :: Γ) ⊢[PRAAx] x ≐ z)
    (off : (neg (j ≐ k) :: Γ) ⊢[PRAAx] y ≐ scalarZero) :
    Γ ⊢[PRAAx] rationalEq (add x (multiply c y)) z := by
  refine .orE (eq_or_ne j k) ?_ ?_
  · refine rationalEq_trans ?_ (rationalEq_trans opposite.wk (rationalEq_of_eq target.eqSymm))
    exact rationalEq_of_eq (add_rationalEq_congr (rationalEq_of_eq hit)
      (rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) pivot)) (rationalEq_multiply_one_right _)))
  · exact rationalEq_trans (rationalEq_of_eq (add_congr rest
      ((multiply_congr (.eqRefl _) off).eqTrans (multiply_zero_right _)))) (rationalEq_add_zero_right _)

private theorem rowElim_prod_cancel (m dst src c1 c2 : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] rationalEq (add c1 c2) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (rowElimMat m dst src c1) (rowElimMat m dst src c2) m m m)
      (identityMat m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hdst, hsrc, hne, hc] using
    [subst_rowElimMat, subst_identityMat, subst_matMul, subst_cell, subst_neg, Fm.subst_eq,
      subst_rationalEq, RationalArithmetic.subst_add, RationalGaussianEmbedding.subst_scalarZero]
  ipra_scope [i, j] _ _ shifting [dst, src, c2]
  ipra_cases (eq_or_ne i dst') as [hit, miss] with [hi, hj, hdst, hsrc, hne, hc]
  · ipra_rw [hit] using [subst_cell, subst_rationalEq]
    refine rationalEq_trans (matMul_rowElim_left_hit _ _ _ _ _ _ _ _ hdst hsrc hne hdst hj (.eqRefl _)) ?_
    refine shear_cancel_at j src' c2' (rationalEq_trans (rationalEq_of_eq (add_commutative _ _)) hc)
      ?_ ?_ ?_ ?_ ?_
    · exact rowElimMat_off_hit _ _ _ _ _ _ hdst.wk hj.wk
        (.impI (hne.wk.wk.impE (Prf.hyp0.eqTrans Prf.hyp1))) (.eqRefl _) Prf.hyp0
    · exact rowElimMat_diag _ _ _ _ _ _ hsrc.wk hj.wk Prf.hyp0.eqSymm
    · exact identityMat_off _ _ _ hdst.wk hj.wk (.impI (hne.wk.wk.impE (Prf.hyp0.eqTrans Prf.hyp1)))
    · exact identity_cell_of_cases hdst.wk hj.wk
        (rowElimMat_diag _ _ _ _ _ _ hdst.wk.wk hj.wk.wk Prf.hyp0)
        (rowElimMat_off_miss _ _ _ _ _ _ hdst.wk.wk hj.wk.wk Prf.hyp0 (.orI₂ Prf.hyp1))
    · exact rowElimMat_off_miss _ _ _ _ _ _ hsrc.wk hj.wk (Order.ne_symm Prf.hyp0) (.orI₂ Prf.hyp0)
  · refine rationalEq_trans (matMul_rowElim_left_miss _ _ _ _ _ _ _ _ hi hj miss) (rationalEq_of_eq ?_)
    exact identity_cell_of_cases hi hj
      (rowElimMat_diag _ _ _ _ _ _ hi.wk hj.wk Prf.hyp0)
      (rowElimMat_off_miss _ _ _ _ _ _ hi.wk hj.wk Prf.hyp0 (.orI₁ miss.wk))

theorem unimodular_rowElim (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] unimodular p (rowElimMat m dst src c) (rowElimMat m dst src (negative c)) m := by
  have hiNeg : Γ ⊢[PRAAx] integral p (negative c) :=
    RationalDeterminantPrimeIntegral.integral_negative p c hp hc
  have h1 := rowElim_prod_cancel m dst src c (negative c) hdst hsrc hne
    (rationalEq_of_eq (subtract_self c))
  have h2 := rowElim_prod_cancel m dst src (negative c) c hdst hsrc hne
    (rationalEq_neg_add_self c)
  exact .andI (integralRect_rowElimMat p m dst src c hp hc)
    (.andI (integralRect_rowElimMat p m dst src (negative c) hp hiNeg) (.andI h1 h2))

theorem unimodular_colElim (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] unimodular p (colElimMat m dst src c) (colElimMat m dst src (negative c)) m :=
  unimodular_rowElim p m src dst c hp hsrc hdst (.impI (.impE hne.wk Prf.hyp0.eqSymm)) hc

/-! ## Section 3: Frobenius First-Column and First-Row Elimination Matrices -/

private def negVecBody : PTm 2 := negative (entry (var 1) (var 0))

def negVec (m v : PTm n) : PTm n := sequence negVecBody m v

ipra_subst negVec [subst_sequence]

theorem negVec_at (m v i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (negVec m v) i ≐ negative (entry v i) := by
  refine (sequence_decode negVecBody hi).eqTrans ?_
  simp only [negVecBody, inst2, RationalArithmetic.subst_negative, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

/-- A pivot at `k` uses only coefficients with `k < i < m`. -/
def integralAfter (p m k v : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift k) (var 0) ⟶
    integral (Syn.shift p) (entry (Syn.shift v) (var 0)))

def oppositeAfter (m k u w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift k) (var 0) ⟶
    rationalEq (add (entry (Syn.shift u) (var 0)) (entry (Syn.shift w) (var 0))) scalarZero)

ipra_subst integralAfter [subst_integral, subst_entry, subst_up_shift]
ipra_subst oppositeAfter [subst_rationalEq, RationalArithmetic.subst_add, subst_entry,
  RationalGaussianEmbedding.subst_scalarZero, subst_up_shift]

theorem oppositeAfter_at {m k u w i : PTm n}
    (h : Γ ⊢[PRAAx] oppositeAfter m k u w) (hi : Γ ⊢[PRAAx] lt i m) (hki : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] rationalEq (add (entry u i) (entry w i)) scalarZero := by
  ipra_elim h at i with [hi, hki] using [oppositeAfter, subst_rationalEq, RationalArithmetic.subst_add,
    subst_entry, RationalGaussianEmbedding.subst_scalarZero]

theorem integralAfter_negVec {p m k v : PTm n} (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (h : Γ ⊢[PRAAx] integralAfter p m k v) : Γ ⊢[PRAAx] integralAfter p m k (negVec m v) := by
  unfold integralAfter at h ⊢
  ipra_enter [hi, hki] with [hp] using [subst_negVec, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (negVec_at _ _ _ hi).eqSymm
    (RationalDeterminantPrimeIntegral.integral_negative _ _ hp ((h.allOpen.wk.wk.impE hi).impE hki))

theorem oppositeAfter_negVec_right (m k v : PTm n) :
    Γ ⊢[PRAAx] oppositeAfter m k v (negVec m v) := by
  unfold oppositeAfter
  ipra_enter [hi, _active] using [subst_negVec]
  exact rationalEq_of_eq ((add_congr (.eqRefl _) (negVec_at _ _ _ hi)).eqTrans (subtract_self _))

theorem oppositeAfter_negVec_left (m k v : PTm n) :
    Γ ⊢[PRAAx] oppositeAfter m k (negVec m v) v := by
  unfold oppositeAfter
  ipra_enter [hi, _active] using [subst_negVec]
  exact rationalEq_trans (rationalEq_of_eq (add_congr (negVec_at _ _ _ hi) (.eqRefl _)))
    (rationalEq_neg_add_self _)

private def firstColElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isLt zero (var 0) * isEq (var 1) zero) (entry (var 2) (var 0)) scalarZero)

def firstColElimMat (m v : PTm n) : PTm n := table firstColElimBody m m v

ipra_subst firstColElimMat [subst_table]

theorem firstColElimMat_at (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐
      condVal (isEq i j) scalarOne (condVal (isLt zero i * isEq j zero) (entry v i) scalarZero) := by
  refine (table_lookup firstColElimBody m m v i j hi hj).eqTrans ?_
  simp only [firstColElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem firstColElimMat_diag (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ scalarOne :=
  (firstColElimMat_at m v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem firstColElimMat_succ_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hipos : Γ ⊢[PRAAx] lt zero i) (hjz : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ entry v i := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) (Prf.hyp0.eqTrans hjz.wk) hipos.wk))
  have b0 := (firstColElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isLt zero i * isEq j zero ≐ one :=
    (congrMul (isLt_of_lt hipos) (isEq_of_eq hjz)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem firstColElimMat_off_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] (i ≐ zero) ⋎ neg (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ scalarZero := by
  have b0 := (firstColElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isLt zero i * isEq j zero ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isLt_of_le (le_congr Prf.hyp0.eqSymm (.eqRefl zero) (le_refl zero))) (.eqRefl _)).eqTrans
        (zero_mul _)
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_firstColElimMat (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (firstColElimMat m v) m m := by
  refine integralRect_intro p (firstColElimMat m v) m m ?_
  simp only [Syn.shift, subst_firstColElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, m₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (firstColElimMat_diag m₂ v₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 1) zero) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (firstColElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
    · refine .orE (eq_or_ne (var 0) zero) ?_ ?_
      · have hipos : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            lt zero (var 1) :=
          Order.lt_of_le_of_ne (zero_le (var 1))
            (.impI (.impE Prf.hyp1.wk Prf.hyp0.eqSymm))
        have hint : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            integral p₂ (entry v₂ (var 1)) := by
          have ru : Δ ⊢[PRAAx] lt (var 1) m₂ ⟶ lt zero (var 1) ⟶
              integral p₂ (entry v₂ (var 1)) := by
            simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₂.allE (var 1)
          exact (ru.wk.wk.wk.impE Prf.hyp1.wk.wk.wk).impE hipos
        exact integral_congr (.eqRefl p₂)
          (firstColElimMat_succ_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            hipos Prf.hyp0).eqSymm hint
      · exact integral_congr (.eqRefl p₂)
          (firstColElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)

theorem matMul_firstColElim_left_zero (A M N v j : PTm n) (hM : Γ ⊢[PRAAx] lt zero M)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (firstColElimMat M v) A M M N) zero j) (cell A zero j) := by
  refine matMul_copy_row hM hj hM (firstColElimMat_diag _ _ _ _ hM hM (.eqRefl _)) ?_
  ipra_enter [hk, hne] with [hM] using [subst_firstColElimMat]
  exact firstColElimMat_off_zero _ _ _ _ hM hk (Order.ne_symm hne) (.orI₂ hne)

theorem matMul_firstColElim_left_pos (A M N v i j : PTm n) (hM : Γ ⊢[PRAAx] lt zero M)
    (hi : Γ ⊢[PRAAx] lt i M) (hipos : Γ ⊢[PRAAx] lt zero i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (firstColElimMat M v) A M M N) i j)
      (add (cell A i j) (multiply (entry v i) (cell A zero j))) := by
  refine matMul_add_row hi hj hi hM (Order.ne_symm (Common.ne_of_lt hipos))
    (firstColElimMat_diag _ _ _ _ hi hi (.eqRefl _))
    (firstColElimMat_succ_zero _ _ _ _ hi hM hipos (.eqRefl _)) ?_
  ipra_enter [hk, hki, hk0] with [hi] using [subst_firstColElimMat]
  exact firstColElimMat_off_zero _ _ _ _ hi hk (Order.ne_symm hki) (.orI₂ hk0)

private def firstRowElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isEq (var 0) zero * isLt zero (var 1)) (entry (var 2) (var 1)) scalarZero)

def firstRowElimMat (m v : PTm n) : PTm n := table firstRowElimBody m m v

ipra_subst firstRowElimMat [subst_table]

theorem firstRowElimMat_at (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐
      condVal (isEq i j) scalarOne (condVal (isEq i zero * isLt zero j) (entry v j) scalarZero) := by
  refine (table_lookup firstRowElimBody m m v i j hi hj).eqTrans ?_
  simp only [firstRowElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem firstRowElimMat_diag (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ scalarOne :=
  (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem firstRowElimMat_zero_succ (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hiz : Γ ⊢[PRAAx] i ≐ zero) (hjpos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ entry v j := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) (Prf.hyp0.eqSymm.eqTrans hiz.wk) hjpos.wk))
  have b0 := (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isEq i zero * isLt zero j ≐ one :=
    (congrMul (isEq_of_eq hiz) (isLt_of_lt hjpos)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem firstRowElimMat_off_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] neg (i ≐ zero) ⋎ (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ scalarZero := by
  have b0 := (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isEq i zero * isLt zero j ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isEq_of_ne Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · exact (congrMul (.eqRefl _) (isLt_of_le (le_congr Prf.hyp0.eqSymm (.eqRefl zero) (le_refl zero)))).eqTrans
        (mul_zero _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_firstRowElimMat (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (firstRowElimMat m v) m m := by
  refine integralRect_intro p (firstRowElimMat m v) m m ?_
  simp only [Syn.shift, subst_firstRowElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, m₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (firstRowElimMat_diag m₂ v₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 0) zero) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (firstRowElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
    · refine .orE (eq_or_ne (var 1) zero) ?_ ?_
      · have hjpos : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            lt zero (var 0) :=
          Order.lt_of_le_of_ne (zero_le (var 0))
            (.impI (.impE Prf.hyp1.wk Prf.hyp0.eqSymm))
        have hint : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            integral p₂ (entry v₂ (var 0)) := by
          have ru : Δ ⊢[PRAAx] lt (var 0) m₂ ⟶ lt zero (var 0) ⟶
              integral p₂ (entry v₂ (var 0)) := by
            simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₂.allE (var 0)
          exact (ru.wk.wk.wk.impE Prf.hyp0.wk.wk.wk).impE hjpos
        exact integral_congr (.eqRefl p₂)
          (firstRowElimMat_zero_succ m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp0 hjpos).eqSymm hint
      · exact integral_congr (.eqRefl p₂)
          (firstRowElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)

theorem matMul_firstRowElim_right_zero (A M N v i : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (firstRowElimMat N v) M N N) i zero) (cell A i zero) := by
  refine matMul_copy_col hi hN hN (firstRowElimMat_diag _ _ _ _ hN hN (.eqRefl _)) ?_
  ipra_enter [hk, hne] with [hN] using [subst_firstRowElimMat]
  exact firstRowElimMat_off_zero _ _ _ _ hk hN hne (.orI₁ hne)

theorem matMul_firstRowElim_right_pos (A M N v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hN : Γ ⊢[PRAAx] lt zero N) (hj : Γ ⊢[PRAAx] lt j N) (hjpos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (firstRowElimMat N v) M N N) i j)
      (add (cell A i j) (multiply (cell A i zero) (entry v j))) := by
  refine matMul_add_col hi hj hj hN (Order.ne_symm (Common.ne_of_lt hjpos))
    (firstRowElimMat_diag _ _ _ _ hj hj (.eqRefl _))
    (firstRowElimMat_zero_succ _ _ _ _ hN hj (.eqRefl _) hjpos) ?_
  ipra_enter [hk, hkj, hk0] with [hj] using [subst_firstRowElimMat]
  exact firstRowElimMat_off_zero _ _ _ _ hk hj hkj (.orI₁ hk0)

private theorem firstColElim_prod_cancel (m v w : PTm n)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift w) (var 0)) (entry (Syn.shift v) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (firstColElimMat m v) (firstColElimMat m w) m m m)
      (identityMat m) m m := by
  have inverse : Γ ⊢[PRAAx] oppositeAfter m zero w v := by
    simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using hc
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [inverse] using
    [subst_matMul, subst_identityMat, subst_firstColElimMat, subst_cell, subst_rationalEq, subst_oppositeAfter]
  ipra_scope [i, j] _ _ shifting [w]
  ipra_cases (lt_or_le zero i) as [active, idle] with [hi, hj, inverse]
  · have hk := lt_of_le_of_lt (le_of_lt active) hi
    refine rationalEq_trans (matMul_firstColElim_left_pos _ _ _ _ _ _ hk hi active hj) ?_
    refine shear_cancel_at j zero (entry w' i)
      (oppositeAfter_at inverse hi active) ?_ ?_ ?_ ?_ ?_
    · exact firstColElimMat_succ_zero _ _ _ _ hi.wk hj.wk active.wk Prf.hyp0
    · exact firstColElimMat_diag _ _ _ _ hk.wk hj.wk Prf.hyp0.eqSymm
    · exact identityMat_off _ _ _ hi.wk hj.wk
        (.impI ((Common.ne_of_lt active).wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0.eqSymm)))
    · exact identity_cell_of_cases hi.wk hj.wk
        (firstColElimMat_diag _ _ _ _ hi.wk.wk hj.wk.wk Prf.hyp0)
        (firstColElimMat_off_zero _ _ _ _ hi.wk.wk hj.wk.wk Prf.hyp0 (.orI₂ Prf.hyp1))
    · exact firstColElimMat_off_zero _ _ _ _ hk.wk hj.wk (Order.ne_symm Prf.hyp0) (.orI₂ Prf.hyp0)
  · have isZero := le_antisymm idle (zero_le i)
    have hz := lt_congr isZero (.eqRefl _) hi
    ipra_rw [isZero] using [subst_cell, subst_rationalEq]
    refine rationalEq_trans (matMul_firstColElim_left_zero _ _ _ _ _ hz hj) (rationalEq_of_eq ?_)
    exact identity_cell_of_cases hz hj
      (firstColElimMat_diag _ _ _ _ hz.wk hj.wk Prf.hyp0)
      (firstColElimMat_off_zero _ _ _ _ hz.wk hj.wk Prf.hyp0 (.orI₁ (.eqRefl _)))

private theorem firstRowElim_prod_cancel (m v w : PTm n)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0)) (entry (Syn.shift w) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (firstRowElimMat m v) (firstRowElimMat m w) m m m)
      (identityMat m) m m := by
  have inverse : Γ ⊢[PRAAx] oppositeAfter m zero v w := by
    simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using hc
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [inverse] using
    [subst_matMul, subst_identityMat, subst_firstRowElimMat, subst_cell, subst_rationalEq, subst_oppositeAfter]
  ipra_scope [i, j] _ _ shifting [v]
  ipra_cases (lt_or_le zero j) as [active, idle] with [hi, hj, inverse]
  · have hk := lt_of_le_of_lt (le_of_lt active) hj
    refine rationalEq_trans (matMul_firstRowElim_right_pos _ _ _ _ _ _ hi hk hj active) ?_
    refine rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _) (RationalAlgebra.multiply_commutative _ _))) ?_
    refine shear_cancel_at i zero (entry v' j)
      (oppositeAfter_at inverse hj active) ?_ ?_ ?_ ?_ ?_
    · exact firstRowElimMat_zero_succ _ _ _ _ hi.wk hj.wk Prf.hyp0 active.wk
    · exact firstRowElimMat_diag _ _ _ _ hi.wk hk.wk Prf.hyp0
    · exact identityMat_off _ _ _ hi.wk hj.wk
        (.impI ((Common.ne_of_lt active).wk.wk.impE (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))
    · exact identity_cell_of_cases hi.wk hj.wk
        (firstRowElimMat_diag _ _ _ _ hi.wk.wk hj.wk.wk Prf.hyp0)
        (firstRowElimMat_off_zero _ _ _ _ hi.wk.wk hj.wk.wk Prf.hyp0 (.orI₁ Prf.hyp1))
    · exact firstRowElimMat_off_zero _ _ _ _ hi.wk hk.wk Prf.hyp0 (.orI₁ Prf.hyp0)
  · have isZero := le_antisymm idle (zero_le j)
    have hz := lt_congr isZero (.eqRefl _) hj
    ipra_rw [isZero] using [subst_cell, subst_rationalEq]
    refine rationalEq_trans (matMul_firstRowElim_right_zero _ _ _ _ _ hi hz) (rationalEq_of_eq ?_)
    exact identity_cell_of_cases hi hz
      (firstRowElimMat_diag _ _ _ _ hi.wk hz.wk Prf.hyp0)
      (firstRowElimMat_off_zero _ _ _ _ hi.wk hz.wk Prf.hyp0 (.orI₂ (.eqRefl _)))

theorem unimodular_firstColElim (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (firstColElimMat m v) (firstColElimMat m (negVec m v)) m := by
  have hv' : Γ ⊢[PRAAx] integralAfter p m zero v := by
    simpa only [integralAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using hv
  refine .andI (integralRect_firstColElimMat p m v hp hv)
    (.andI (integralRect_firstColElimMat p m (negVec m v) hp ?_)
      (.andI (firstColElim_prod_cancel m v (negVec m v) ?_)
        (firstColElim_prod_cancel m (negVec m v) v ?_)))
  · simpa only [integralAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using integralAfter_negVec hp hv'
  · simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using
      oppositeAfter_negVec_left (Γ := Γ) m zero v
  · simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using
      oppositeAfter_negVec_right (Γ := Γ) m zero v

theorem unimodular_firstRowElim (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (firstRowElimMat m v) (firstRowElimMat m (negVec m v)) m := by
  have hv' : Γ ⊢[PRAAx] integralAfter p m zero v := by
    simpa only [integralAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using hv
  refine .andI (integralRect_firstRowElimMat p m v hp hv)
    (.andI (integralRect_firstRowElimMat p m (negVec m v) hp ?_)
      (.andI (firstRowElim_prod_cancel m v (negVec m v) ?_)
        (firstRowElim_prod_cancel m (negVec m v) v ?_)))
  · simpa only [integralAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using integralAfter_negVec hp hv'
  · simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using
      oppositeAfter_negVec_right (Γ := Γ) m zero v
  · simpa only [oppositeAfter, Syn.shift, ConciseIPRA.PTm.subst_zero] using
      oppositeAfter_negVec_left (Γ := Γ) m zero v

#print axioms swapMat_at
#print axioms matMul_cell_pair
#print axioms matMul_copy_row
#print axioms matMul_copy_col
#print axioms matMul_add_row
#print axioms matMul_add_col
#print axioms matMul_swap_left
#print axioms matMul_swap_right
#print axioms unimodular_swap
#print axioms matMul_rowElim_left_hit
#print axioms matMul_rowElim_left_miss
#print axioms matMul_colElim_right_hit
#print axioms matMul_colElim_right_miss
#print axioms unimodular_rowElim
#print axioms unimodular_colElim
#print axioms matMul_firstColElim_left_zero
#print axioms matMul_firstColElim_left_pos
#print axioms matMul_firstRowElim_right_zero
#print axioms matMul_firstRowElim_right_pos
#print axioms unimodular_firstColElim
#print axioms unimodular_firstRowElim

end LeanProofs.IPRA.Analysis.RationalElementaryMatrices
