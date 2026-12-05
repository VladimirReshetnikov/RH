import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.GaussianRationalFullReducedSpan

/-!
# Exact bounded membership test for the computed reduced row span

The target's tagged coordinates determine the coefficients of all
marked rows in any representation. Unmarked rows contribute zero.
The actual candidate coefficients therefore represent the target if
any coefficient list does. The bounded test checks that candidate at
all original column indices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReducedSpanMembership

open_ipra
open GaussianRationalHorner (qmul qzero)
open GaussianRationalRowElimination (shape)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowSpan
  (columnBody columnData combinationAt rowCombination column_body_at combination_lookup
    combination_canonical membership membership_at)
open GaussianRationalEliminationTagProfile (rowColumn row_column_found)
open GaussianRationalFreeColumnVector (pivotRow pivot_row_at field_zero_at)
open GaussianRationalRankNullityCriterion (finalMatrix finalHistory reader reader_at)
open GaussianRationalEliminationLoop (matrix history)
open GaussianRationalFullReducedSpan (weights weights_lookup tagged_column)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalValueEquality
  (recode_equal_of_equal_values equal_values_of_recode_equal qmul_right_recode_equal)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_intro all_cases eq_of_eqb eqb_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_column_combination (A R N C j i : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N) (hj : Γ ⊢[PRAAx] lt j N) (hi : Γ ⊢[PRAAx] lt i R)
    (tag : Γ ⊢[PRAAx] entry (finalHistory A R N) j ≐ succ i) :
    Γ ⊢[PRAAx] combinationAt (finalMatrix A R N) R C j ≐ recode (entry C i) := by
  have hp := pivot_row_at (finalHistory A R N) j i tag
  exact (GaussianRationalFullReducedSpan.tagged_column_combination A R N C j hA hj
    (.impI (succ_ne_zero (tag.wk.eqSymm.eqTrans Prf.hyp0))) (lt_congr hp.eqSymm (.eqRefl _) hi)).eqTrans
    (recode_congr (Foundations.SequenceComposition.entry_congr (.eqRefl _) hp))

theorem value_at (E R N C v j : PTm n) (h : Γ ⊢[PRAAx] membership E R N C v)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (entry v j) ≐ combinationAt E R C j :=
  (recode_equal_of_equal_values _ _ (membership_at E R N C v j h hj)).eqTrans
    ((recode_eq _ (combination_canonical E R N C j hj)).eqTrans (combination_lookup E R N C j hj))

theorem candidate_summand (A R N C v i j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (h : Γ ⊢[PRAAx] membership (finalMatrix A R N) R N C v)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qmul (entry (weights A R N v) i) (cell (finalMatrix A R N) i j) ≐
      qmul (entry C i) (cell (finalMatrix A R N) i j) := by
  let H := finalHistory A R N
  let E := finalMatrix A R N
  let p := rowColumn A R N N i
  refine .orE (GaussianRationalPivotSearch.available_cases H N i) ?_ ?_
  · have hit := row_column_found (Γ := (GaussianRationalPivotSearch.available H N i ≐ zero) :: Γ)
      A R N N i Prf.hyp0
    have selection : (GaussianRationalPivotSearch.available H N i ≐ zero) :: Γ ⊢[PRAAx]
        recode (entry (weights A R N v) i) ≐ recode (entry v p) :=
      recode_congr (weights_lookup A R N v i hi.wk)
    have coefficient := selection.eqTrans ((value_at E R N C v p h.wk (.andE₁ hit)).eqTrans
      (marked_column_combination A R N C p i hA.wk (.andE₁ hit) hi.wk (.andE₁ (.andE₂ hit))))
    exact (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      ((qmul_right_recode_equal _ _ _ coefficient).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))
  · have unmarked := GaussianRationalPivotSearch.available_unmarked
      (Γ := (GaussianRationalPivotSearch.available H N i ≐ one) :: Γ) H N i Prf.hyp0
    have z := field_zero_at E N i j
      (GaussianRationalAnnihilatorVector.reduced_unmarked_row A R N i hA.wk hi.wk unmarked) hj.wk
    have productZero (w : PTm n) : (GaussianRationalPivotSearch.available H N i ≐ one) :: Γ ⊢[PRAAx]
        qmul w (cell E i j) ≐ qzero :=
      (qmul_recode_right _ _).eqSymm.eqTrans ((qmul_congr (.eqRefl _) z).eqTrans (qmul_zero_right _))
    exact (productZero _).eqTrans (productZero _).eqSymm

theorem candidate_coordinate (A R N C v j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (h : Γ ⊢[PRAAx] membership (finalMatrix A R N) R N C v) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] combinationAt (finalMatrix A R N) R (weights A R N v) j ≐
      combinationAt (finalMatrix A R N) R C j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hA, h, hj]
  exact (column_body_at _ _ _ (var 0)).eqTrans
    ((candidate_summand _ _ _ _ _ (var 0) _ hA h hi hj).eqTrans (column_body_at _ _ _ (var 0)).eqSymm)

def checkCoordinate (E R C v j : PTm n) : PTm n :=
  eqb (recode (entry v j)) (combinationAt E R C j)

def checkData (E R C v : PTm n) : PTm n := pairT E (pairT R (pairT C v))

def checkBody : PTm 2 := checkCoordinate (fstT (var 1)) (fstT (sndT (var 1)))
  (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

def test (A R N v : PTm n) : PTm n :=
  allB checkBody N (checkData (finalMatrix A R N) R (weights A R N v) v)

ipra_subst checkCoordinate

ipra_subst checkData

ipra_subst test

theorem check_body_at (E R C v j : PTm n) :
    Γ ⊢[PRAAx] inst2 checkBody j (checkData E R C v) ≐ checkCoordinate E R C v j := by
  have tail := snd_pair (Γ := Γ) E (pairT R (pairT C v))
  have last := (congrSnd tail).eqTrans (snd_pair R (pairT C v))
  simp only [checkBody, inst2, subst_checkCoordinate, checkData, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (checkCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [fst_pair _ _, tail.fstE, last.fstE, last.sndE, .eqRefl _] using [subst_checkCoordinate]

theorem test_cases (A R N v : PTm n) :
    Γ ⊢[PRAAx] (test A R N v ≐ zero) ⋎ (test A R N v ≐ one) := all_cases checkBody _ _

theorem test_coordinate (A R N v j : PTm n) (h : Γ ⊢[PRAAx] test A R N v ≐ one)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (entry v j) ≐ combinationAt (finalMatrix A R N) R (weights A R N v) j := by
  let E := finalMatrix A R N
  let C := weights A R N v
  let d := checkData E R C v
  have pass := all_elim checkBody (x := d) h hj
  have eval := check_body_at (Γ := Γ) E R C v j
  have bit : Γ ⊢[PRAAx] checkCoordinate E R C v j ≐ one := by
    refine .orE (eqb_cases (recode (entry v j)) (combinationAt E R C j)) ?_ Prf.hyp0
    exact .botE _ (.impE pass.wk (eval.wk.eqTrans Prf.hyp0))
  exact eq_of_eqb bit

theorem test_sound (A R N v : PTm n) (h : Γ ⊢[PRAAx] test A R N v ≐ one) :
    Γ ⊢[PRAAx] membership (finalMatrix A R N) R N (weights A R N v) v := by
  ipra_enter [hj] with [h]
  exact equal_values_of_recode_equal _ _
    ((test_coordinate _ _ _ _ (var 0) h hj).eqTrans
      ((recode_eq _ (combination_canonical _ _ _ _ (var 0) hj)).eqTrans
        (combination_lookup _ _ _ _ (var 0) hj)).eqSymm)

theorem test_complete (A R N C v : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (h : Γ ⊢[PRAAx] membership (finalMatrix A R N) R N C v) :
    Γ ⊢[PRAAx] test A R N v ≐ one := by
  refine all_intro checkBody ?_
  ipra_enter [hj] with [hA, h]
  exact .impI (one_ne_zero _
    (((check_body_at _ _ _ _ (var 0)).eqTrans
      (eqb_of_eq ((value_at _ _ _ _ _ (var 0) h hj).eqTrans
        (candidate_coordinate _ _ _ _ _ (var 0) hA h hj).eqSymm))).wk.eqSymm.eqTrans Prf.hyp0))

theorem actual_reduced_test_sound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (test (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      membership (finalMatrix (var 0) (var 1) (var 2)) (var 1) (var 2)
        (weights (var 0) (var 1) (var 2) (var 3)) (var 3)) :=
  closeUniv 4 (.impI (test_sound _ _ _ _ Prf.hyp0))

theorem actual_reduced_test_complete_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (shape (var 0) (var 1) (var 2) ⟶
      membership (finalMatrix (var 0) (var 1) (var 2)) (var 1) (var 2) (var 3) (var 4) ⟶
      test (var 0) (var 1) (var 2) (var 4) ≐ one) :=
  closeUniv 5 (.impI (.impI (test_complete _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalReducedSpanMembership
