import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiDiagonal

/-! # The effect of a Jacobi step on row inner products -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (negative add)
open RationalDivision (subtract subtract_congr rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum_ext termwiseEq subst_term subst_sum)
open RationalMatrixAlgebra (condVal_one condVal_zero isEq_of_eq isEq_of_ne)
open RationalJacobi (rotation spread)
open RationalScalarRing
open RationalTwoColumnSum (difference away)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j r t x c s : PTm n}

def part (im : Bool) (u v : PTm n) :=
  match im with
  | true => imagPair u v
  | false => realPair u v

def component (im : Bool) := if im then imagBody else crossBody

def rowData (T m k r t : PTm n) := pairT (transpose T m k) (pairT r t)

def rowPart (im : Bool) (T m k r t : PTm n) :=
  RationalFiniteSum.sum (component im) k (rowData T m k r t)

ipra_subst rowData [subst_transpose]
ipra_subst rowPart [subst_sum,subst_rowData]

theorem part_congr (im : Bool) {u v U V : PTm n} (a : Γ ⊢[PRAAx] u ≐ U) (b : Γ ⊢[PRAAx] v ≐ V) :
    Γ ⊢[PRAAx] part im u v ≐ part im U V := by
  cases im
  · exact realPair_congr a b
  · exact subtract_congr (multiply_congr (congrFst a) (congrSnd b))
      (multiply_congr (congrSnd a) (congrFst b))

theorem part_at (im : Bool) (T : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] inst2 (component im) x (rowData T m k r t) ≐ part im (cell T r x) (cell T t x) := by
  refine Prf.eqTrans ?_ (part_congr im (transpose_lookup T m k x r hx hr) (transpose_lookup T m k x t hx ht))
  cases im
  · exact cross_at _ _ _ _
  · exact imag_at _ _ _ _

theorem part_quarter (im : Bool) (u v : PTm n) :
    Γ ⊢[PRAAx] rationalEq (part im (quarter u) (quarter v)) (part im u v) := by
  apply derive
  cases im <;> ipra_scalar_norm [part,realPair,imagPair,quarter] <;>
    simp only [exactEq (fst_pair (Γ := Γ) _ _),exactEq (snd_pair (Γ := Γ) _ _),value_neg] <;> ring

theorem part_mix (im : Bool) (u v w z : PTm n) (rot : Γ ⊢[PRAAx] rotation c s) :
    Γ ⊢[PRAAx] rationalEq (add (part im (mix c s u v) (mix c s w z))
      (part im (mix (negative s) c u v) (mix (negative s) c w z)))
      (add (part im u w) (part im v z)) := by
  have h := sound rot
  ipra_scalar_norm [spread,RationalJacobi.sq] at h
  apply derive
  let a := value Γ (part im u w) + value Γ (part im v z)
  have e := congrArg (fun y => a * y) h
  dsimp only [a] at e
  cases im <;> ipra_scalar_norm [part,realPair,imagPair,mix_real,mix_imag] at e ⊢ <;>
    linear_combination e

theorem phase_part (im : Bool) (T i : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] rationalEq (part im (cell (phase T m k i) r x) (cell (phase T m k i) t x))
      (part im (cell T r x) (cell T t x)) := by
  have a := phase_at T i hr hx
  have b := phase_at T i ht hx
  ipra_cases (eq_or_ne i x) as [hit,miss] with [a,b]
  · have e := isEq_of_eq hit
    exact rationalEq_trans (rationalEq_of_eq (part_congr im (a.eqTrans (condVal_one e))
      (b.eqTrans (condVal_one e)))) (part_quarter _ _ _)
  · have e := isEq_of_ne miss
    exact rationalEq_of_eq (part_congr im (a.eqTrans (condVal_zero e)) (b.eqTrans (condVal_zero e)))

theorem phase_rows (im : Bool) (T k i : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] rowPart im (phase T m k i) m k r t ≐ rowPart im T m k r t := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hx] with [hr,ht] using [subst_rationalEq,subst_term,subst_rowData,subst_phase]
  exact rationalEq_trans (rationalEq_of_eq (part_at im _ hr ht hx))
    (rationalEq_trans (phase_part im _ _ hr ht hx) (rationalEq_of_eq (part_at im _ hr ht hx).eqSymm))

theorem rows_away (im : Bool) (T k i j c s : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] away (component im) k i j (rowData T m k r t)
      (rowData (turn T m k i j c s) m k r t) := by
  unfold away
  ipra_enter [hx,hi,hj] with [hr,ht] using [subst_rationalEq,subst_inst2,subst_rowData,subst_turn]
  exact rationalEq_of_eq (ipra_chain [part_at im _ hr ht hx,
    (part_congr im (turn_other _ _ _ hr hx hi hj) (turn_other _ _ _ ht hx hi hj)).eqSymm,
    (part_at im _ hr ht hx).eqSymm])

theorem turn_rows (im : Bool) (T : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (rot : Γ ⊢[PRAAx] rotation c s) :
    Γ ⊢[PRAAx] rationalEq (rowPart im (turn T m k i j c s) m k r t) (rowPart im T m k r t) := by
  let V := turn T m k i j c s
  have a := (part_at im V hr ht hi).eqTrans
    (part_congr im (turn_first T j c s hr hi) (turn_first T j c s ht hi))
  have b := (part_at im V hr ht hj).eqTrans
    (part_congr im (turn_second T c s hr hj hne) (turn_second T c s ht hj hne))
  have d := sound (difference hi hj hne (rows_away im T k i j c s hr ht))
  have e := sound (part_mix im (cell T r i) (cell T r j) (cell T t i) (cell T t j) rot)
  rw [value_sub,value_sub,exactEq (add_congr a b),
    exactEq (add_congr (part_at im T hr ht hi) (part_at im T hr ht hj)),e] at d
  apply derive
  unfold rowPart
  linear_combination d

theorem row_congr (im : Bool) (m k r t : PTm n) {U : PTm n} (e : Γ ⊢[PRAAx] T ≐ U) :
    Γ ⊢[PRAAx] rowPart im T m k r t ≐ rowPart im U m k r t := by
  ipra_congr (rowPart im (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e,.eqRefl m,.eqRefl k,.eqRefl r,.eqRefl t] using [subst_rowPart]

theorem orient_rows (im : Bool) (T k i j : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] rowPart im (orient T m k i j) m k r t ≐ rowPart im T m k r t := by
  ipra_cases (orient_cases T m k i j) as [re,imag] with [hr,ht]
  · exact row_congr im _ _ _ _ re.andE₂
  · exact (row_congr im _ _ _ _ imag.andE₂).eqTrans (phase_rows im _ _ _ hr ht)

theorem legalMove_rows (im : Bool) {U Q : PTm n} (h : Γ ⊢[PRAAx] legalMove T U m k Q)
    (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] rationalEq (rowPart im U m k r t) (rowPart im T m k r t) := by
  unfold legalMove at h
  ipra_cases h as [same,move] with [hr,ht]
  · exact rationalEq_of_eq (row_congr im _ _ _ _ same)
  · refine rationalEq_trans (rationalEq_of_eq (row_congr im _ _ _ _ move.andE₂.andE₂.andE₂.andE₂)) ?_
    exact rationalEq_trans (turn_rows im _ hr ht move.andE₁ move.andE₂.andE₁ move.andE₂.andE₂.andE₁
      move.andE₂.andE₂.andE₂.andE₁) (rationalEq_of_eq (orient_rows im _ _ _ _ hr ht))

theorem move_pairing {U Q : PTm n} (h : Γ ⊢[PRAAx] legalMove T U m k Q)
    (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] pairing (transpose U m k) k r t ≐ pairing (transpose T m k) k r t := by
  have p (im : Bool) : Γ ⊢[PRAAx] rowPart im U m k r t ≐ rowPart im T m k r t :=
    ipra_chain [(RationalNormalForm.normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)).eqSymm,
      RationalDivision.recode_eq_of_rationalEq (legalMove_rows im h hr ht),
      RationalNormalForm.normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _)]
  exact congrPairT (p false) (p true)

theorem iteration_pairing {Q : PTm n} (T k N : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] pairing (transpose (iterate T m k Q N) m k) k r t ≐
      pairing (transpose T m k) k r t := by
  ipra_induct N using [subst_pairing,subst_transpose,subst_iterate]
  · ipra_rw [iterate_zero] using [subst_pairing,subst_transpose]
  · ipra_step [ih] with [hq,hr,ht] using [subst_pairing,subst_transpose,subst_iterate]
    exact (move_pairing (legal_advance hq (iterate_succ _ _ _ _ _)) hr ht).eqTrans ih

/-- The row Gram matrix is preserved entry by entry, as an exact code equality. -/
theorem representative_pairing {Q : PTm n} (T k : PTm n) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] lt r m) (ht : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] pairing (transpose (representative T m k Q) m k) k r t ≐
      pairing (transpose T m k) k r t :=
  iteration_pairing T k _ hq hr ht

#print axioms subst_rowData
#print axioms subst_rowPart
#print axioms part_congr
#print axioms part_at
#print axioms part_quarter
#print axioms part_mix
#print axioms phase_part
#print axioms phase_rows
#print axioms rows_away
#print axioms turn_rows
#print axioms row_congr
#print axioms orient_rows
#print axioms legalMove_rows
#print axioms move_pairing
#print axioms iteration_pairing
#print axioms representative_pairing

end LeanProofs.IPRA.Analysis.GaussianJacobi
