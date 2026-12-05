import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalRowSpanPivotTransfer
import IPRADerivations.Analysis.RationalArithmetic.Spans.GaussianRationalRowSpan
import IPRADerivations.Analysis.Polynomials.Elimination.Superelliptic.Subspaces.GaussianSuperellipticSubspaceFromSpan

/-!
# Prepending a row outside a Gaussian rational span

The computed column rank of the transpose tests independence of the
original rows. A relation for the extended table splits into the new
first row with its leading coefficient and the combination of the
original rows with the remaining coefficients. If the leading
coefficient is nonzero, its negative reciprocal gives a representation
of the new row in the original span. Otherwise the remaining
coefficients form a relation in the original rows.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup subst_scaled)
open GaussianRationalFiberVandermonde (table table_length table_row_length table_lookup subst_table)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first
  multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qzero qmul qadd qmul_canonical subst_qzero)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion
  (rank rank_bound zeroVector zero_vector_at zero_nonzero_absurd full_count_null_zero)
open GaussianRationalRowElimination (shape rowDot dot_body_at nullRows null_at)
open GaussianRationalRowSpan
  (combinationAt columnBody columnData column_body_at combination_lookup subst_columnData)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr qmul_zero_left qzero_add)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients)
open GaussianTranslatedNonconstant (recode recode_canonical recode_congr recode_eq)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def transposeBody : PTm 3 := cell (var 2) (var 1) (var 0)

/-- The actual transpose of the selected rectangular cells. -/
def transpose (A R N : PTm n) : PTm n := table transposeBody N R A

ipra_subst transpose [subst_table]

theorem transpose_shape (A R N : PTm n) : Γ ⊢[PRAAx] shape (transpose A R N) N R := by
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi]
  exact table_row_length transposeBody _ _ _ (var 0) hi

theorem transpose_lookup (A R N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] cell (transpose A R N) i j ≐ cell A j i := by
  simpa [transpose, transposeBody, subst_cell] using table_lookup transposeBody N R A i j hi hj

theorem transpose_dot (A R N C j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rowDot (transpose A R N) R C j ≐ combinationAt A R C j := by
  unfold rowDot combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hj]
  exact (dot_body_at _ _ _ (var 0)).eqTrans
    ((qmul_congr (transpose_lookup _ _ _ _ _ hj hk) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (column_body_at _ _ _ _).eqSymm))

/-- The first row of the child is the new vector, in canonical scalar codes. -/
def firstRow (B v N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶
  cell (Syn.shift B) zero (var 0) ≐ recode (entry (Syn.shift v) (var 0)))

/-- The remaining rows of the child agree with the old rows in order. -/
def laterRow (A B i N : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶
  cell (Syn.shift B) (succ (Syn.shift i)) (var 0) ≐ cell (Syn.shift A) (Syn.shift i) (var 0))

def laterRows (A B R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ laterRow (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift N))

ipra_subst firstRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst laterRow [Syn.subst_shift, Syn.shift_subst]
ipra_subst laterRows [Syn.subst_shift, Syn.shift_subst]

theorem first_row_at (B v N j : PTm n) (h : Γ ⊢[PRAAx] firstRow B v N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell B zero j ≐ recode (entry v j) := by
  ipra_elim h at j with [hj] using [firstRow]

theorem later_rows_at (A B R N i j : PTm n) (h : Γ ⊢[PRAAx] laterRows A B R N)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell B (succ i) j ≐ cell A i j := by
  have row : Γ ⊢[PRAAx] laterRow A B i N := by ipra_elim h at i with [hi] using [laterRows]
  ipra_elim row at j with [hj] using [laterRow]

private def tailBody : PTm 2 := entry (var 1) (succ (var 0))
private def tail (C R : PTm n) : PTm n := sequence tailBody R C
ipra_subst tail [subst_sequence]

private theorem tail_length (C R : PTm n) : Γ ⊢[PRAAx] length (tail C R) ≐ R := sequence_length _ _ _

private theorem tail_at (C R i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] entry (tail C R) i ≐ entry C (succ i) := by
  simpa [tail, tailBody, inst2, subst_entry] using sequence_decode tailBody hi (x := C)

private theorem split_combination (A B v R N C j : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] combinationAt B (succ R) C j ≐
      qadd (qmul (recode (entry C zero)) (entry v j)) (combinationAt A R (tail C R) j) := by
  refine (sum_shift_first columnBody R (columnData B C j)).eqTrans (qadd_congr
    ((column_body_at B C j zero).eqTrans
      ((qmul_congr (.eqRefl _) (first_row_at B v N j head hj)).eqTrans
        ((qmul_recode_right _ _).eqTrans (qmul_recode_left _ _).eqSymm))) ?_)
  unfold combinationAt
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [rest, hj] using [inst2_shiftBody]
  exact (column_body_at _ _ _ _).eqTrans
    ((qmul_congr (tail_at _ _ _ hi).eqSymm (later_rows_at _ _ _ _ _ _ rest hi hj)).eqTrans
      (column_body_at _ _ _ _).eqSymm)

private theorem scaled_combination (A R C s j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ R) :
    Γ ⊢[PRAAx] combinationAt A R (scaled C s) j ≐ qmul s (combinationAt A R C j) := by
  unfold combinationAt
  refine (GaussianRationalFiniteSum.sum_congr_bounded columnBody (multiplyBody columnBody) _ _ _ ?_).eqTrans
    (sum_multiply _ _ _ _)
  ipra_enter [hi] with [hC]
  exact ((column_body_at _ _ _ (var 0)).eqTrans
    ((qmul_congr (scaled_lookup _ _ _ (lt_congr (.eqRefl _) hC.eqSymm hi)) (.eqRefl _)).eqTrans
      (GaussianReciprocalHorner.qmul_associative _ _ _))).eqTrans
    ((multiply_body_at columnBody _ (var 0) _).eqTrans
      (qmul_congr (.eqRefl _) (column_body_at _ _ _ _))).eqSymm

private theorem solve_leading_coefficient (a x y : PTm n) (ha : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero)) (h : Γ ⊢[PRAAx] qadd (qmul a x) y ≐ qzero) :
    Γ ⊢[PRAAx] qmul (qnegative (GaussianRationalReciprocal.reciprocal a)) y ≐ recode x := by
  let w := GaussianRationalReciprocal.reciprocal a
  have unit : Γ ⊢[PRAAx] qmul a w ≐ qone := GaussianRationalReciprocal.reciprocal_identity _
    (GaussianRationalFiniteRoots.norm_positive_of_nonzero _ ha hne)
  have separate : Γ ⊢[PRAAx] qmul a x ≐ qnegative y := by
    refine (GaussianReciprocalHorner.qsub_add_cancel (qmul a x) y (qmul_canonical a x)).eqSymm.eqTrans ?_
    exact (qsub_congr h (.eqRefl _)).eqTrans (qzero_add _ (qnegative_canonical y))
  exact (GaussianRationalRowSpanPivotTransfer.negative_cross w y).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl w) separate.eqSymm).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative _ _).eqTrans unit) (.eqRefl _)).eqTrans
          (GaussianRationalFiniteProduct.raw_one_left x)))))

private def leading (C : PTm n) : PTm n := recode (entry C zero)
ipra_subst leading

private def splitZero (A v R N C : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    qadd (qmul (leading (Syn.shift C)) (entry (Syn.shift v) (var 0)))
      (combinationAt (Syn.shift A) (Syn.shift R) (tail (Syn.shift C) (Syn.shift R)) (var 0)) ≐ qzero)

ipra_subst splitZero [Syn.subst_shift, Syn.shift_subst]

private theorem split_zero_at (A v R N C j : PTm n) (h : Γ ⊢[PRAAx] splitZero A v R N C)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qadd (qmul (leading C) (entry v j)) (combinationAt A R (tail C R) j) ≐ qzero := by
  ipra_elim h at j with [hj] using [splitZero]

private theorem child_null_split (A B v R N C : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (h : Γ ⊢[PRAAx] nullRows (transpose B (succ R) N) N (succ R) C) :
    Γ ⊢[PRAAx] splitZero A v R N C := by
  ipra_enter [hj] with [head, rest, h]
  exact (split_combination _ _ _ _ _ _ (var 0) head rest hj).eqSymm.eqTrans
    ((transpose_dot _ _ _ _ _ hj).eqSymm.eqTrans (null_at _ _ _ _ _ h hj))

private theorem member_of_nonzero_leading (A v R N C : PTm n)
    (h : Γ ⊢[PRAAx] splitZero A v R N C)
    (hne : Γ ⊢[PRAAx] neg (leading C ≐ qzero)) :
    Γ ⊢[PRAAx] hasCoefficients A R N v := by
  let factor := qnegative (GaussianRationalReciprocal.reciprocal (leading C))
  let coeff := scaled (tail C R) factor
  refine .exI coeff ?_
  simp only [hasCoefficients, Fm.subst_and, Fm.subst_eq, subst_length,
    GaussianRationalRowSpan.subst_membership, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  refine .andI ((scaled_length (tail C R) factor).eqTrans (tail_length C R)) ?_
  ipra_enter [hj] with [h, hne] using [factor, coeff]
  have solved := solve_leading_coefficient _ _ _ (recode_canonical _) hne (split_zero_at _ _ _ _ _ (var 0) h hj)
  have read := (combination_lookup _ _ _ _ _ hj).eqTrans
    ((scaled_combination _ _ _ _ _ (tail_length _ _)).eqTrans solved)
  exact equal_values_of_recode_equal _ _ (read.eqSymm.eqTrans
    (recode_eq _ (GaussianRationalRowSpan.combination_canonical _ _ _ _ _ hj)).eqSymm)

private theorem tail_null (A v R N C : PTm n)
    (h : Γ ⊢[PRAAx] splitZero A v R N C) (hz : Γ ⊢[PRAAx] leading C ≐ qzero) :
    Γ ⊢[PRAAx] nullRows (transpose A R N) N R (tail C R) := by
  ipra_enter [hj] with [h, hz]
  exact (transpose_dot _ _ _ _ (var 0) hj).eqTrans
    (((qadd_congr ((qmul_congr hz (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _))).eqSymm.eqTrans (split_zero_at _ _ _ _ _ (var 0) h hj))

private theorem zero_vector_from_parts (C R : PTm n)
    (h0 : Γ ⊢[PRAAx] leading C ≐ qzero) (hs : Γ ⊢[PRAAx] zeroVector (tail C R) R) :
    Γ ⊢[PRAAx] zeroVector C (succ R) := by
  ipra_enter [hi] with [h0, hs]
  refine .orE (zero_or_succ (var 0)) ?_ ?_
  · exact (recode_congr (entry_congr (.eqRefl _) Prf.hyp0)).eqTrans h0.wk
  · have earlier := Order.le_of_lt_succ (lt_congr (Prf.hyp0 : _ ⊢[PRAAx] var 0 ≐ succ (pred (var 0))) (.eqRefl _) hi.wk)
    exact (recode_congr ((entry_congr (.eqRefl _) Prf.hyp0).eqTrans (tail_at _ _ _ earlier).eqSymm)).eqTrans
      (zero_vector_at _ _ _ hs.wk earlier)

/-- An independent list remains independent when the first new row is outside its span. -/
theorem prepend_rank (A B v R N : PTm n)
    (head : Γ ⊢[PRAAx] firstRow B v N) (rest : Γ ⊢[PRAAx] laterRows A B R N)
    (oldRank : Γ ⊢[PRAAx] rank (transpose A R N) N R ≐ R)
    (outside : Γ ⊢[PRAAx] neg (hasCoefficients A R N v)) :
    Γ ⊢[PRAAx] rank (transpose B (succ R) N) N (succ R) ≐ succ R := by
  let T := transpose B (succ R) N
  refine .orE (lt_or_eq_of_le (rank_bound T N (succ R))) ?_ Prf.hyp0
  let Δ := lt (rank T N (succ R)) (succ R) :: Γ
  let C := GaussianRationalAnnihilatorVector.run T N (succ R)
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) T N (succ R)
    (.andI (transpose_shape B (succ R) N) Prf.hyp0)
  have split := child_null_split (Γ := Δ) A B v R N C head.wk rest.wk cert.andE₂.andE₂
  have h0 : Δ ⊢[PRAAx] leading C ≐ qzero := by
    refine .orE (eq_or_ne (leading C) qzero) Prf.hyp0 ?_
    exact .botE _ (.impE outside.wk.wk (member_of_nonzero_leading A v R N C split.wk Prf.hyp0))
  have rem := full_count_null_zero (transpose A R N) N R (tail C R)
    (transpose_shape A R N) oldRank.wk (tail_null A v R N C split h0)
  exact .botE _ (zero_nonzero_absurd C (succ R) (zero_vector_from_parts C R h0 rem) cert.andE₂.andE₁)

theorem actual_prepend_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (firstRow (var 1) (var 2) (var 4) ⟶ laterRows (var 0) (var 1) (var 3) (var 4) ⟶
      rank (transpose (var 0) (var 3) (var 4)) (var 4) (var 3) ≐ var 3 ⟶
      neg (hasCoefficients (var 0) (var 3) (var 4) (var 2)) ⟶
      rank (transpose (var 1) (succ (var 3)) (var 4)) (var 4) (succ (var 3)) ≐ succ (var 3)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (prepend_rank _ _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence
