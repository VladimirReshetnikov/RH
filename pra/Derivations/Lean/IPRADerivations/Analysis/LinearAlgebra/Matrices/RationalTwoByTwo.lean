import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Fubini
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSmallTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction

/-! # Two-by-two rational tables with specified entries -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTwoByTwo

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (same subst_same read)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode stack_zero stack_succ)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (select select_zero select_one subst_select)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm n}

def pair (a b : PTm n) :=
  sequence (select (var 0) (fstT (var 1)) (sndT (var 1))) two (pairT a b)

def square (a b c d : PTm n) := pair (pair a b) (pair c d)

ipra_subst pair [subst_sequence,subst_pairT]
ipra_subst square [subst_pair]

private theorem pick (a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 (select (var 0) (fstT (var 1)) (sndT (var 1))) i (pairT a b) ≐ select i a b := by
  ipra_eval [subst_select]

theorem first (a b : PTm n) : Γ ⊢[PRAAx] entry (pair a b) zero ≐ a :=
  (sequence_decode _ (show Γ ⊢[PRAAx] lt zero two from Common.one_le_two)).eqTrans
    ((pick a b zero).eqTrans (select_zero _ _ _ (.eqRefl _)))

theorem second (a b : PTm n) : Γ ⊢[PRAAx] entry (pair a b) one ≐ b :=
  (sequence_decode _ (show Γ ⊢[PRAAx] lt one two from le_refl two)).eqTrans
    ((pick a b one).eqTrans (select_one _ _ _ (.eqRefl _)))

/-- The first field stores the length. The stack stores the last entry first. -/
theorem pair_code (a b : PTm n) : Γ ⊢[PRAAx] pair a b ≐ pairT two (pairT b (pairT a zero)) := by
  let f : PTm 2 := select (var 0) (fstT (var 1)) (sndT (var 1))
  let x := pairT a b
  refine congrPairT (.eqRefl two) ((stack_succ f one x).eqTrans (congrPairT ?_ ?_))
  · exact (pick a b one).eqTrans (select_one _ _ _ (.eqRefl _))
  exact (stack_succ f zero x).eqTrans (congrPairT
    ((pick a b zero).eqTrans (select_zero _ _ _ (.eqRefl _))) (stack_zero f x))

/-- The entire two-by-two matrix is one code, including both row codes. -/
theorem square_code (a b c d : PTm n) :
    let S := fun u v : PTm n => pairT two (pairT v (pairT u zero))
    Γ ⊢[PRAAx] square a b c d ≐ S (S a b) (S c d) :=
  (pair_code (pair a b) (pair c d)).eqTrans
    (congrPairT (.eqRefl two) (congrPairT (pair_code c d) (congrPairT (pair_code a b) (.eqRefl zero))))

theorem at00 (a b c d : PTm n) : Γ ⊢[PRAAx] cell (square a b c d) zero zero ≐ a :=
  (entry_congr (first _ _) (.eqRefl _)).eqTrans (first a b)

theorem at01 (a b c d : PTm n) : Γ ⊢[PRAAx] cell (square a b c d) zero one ≐ b :=
  (entry_congr (first _ _) (.eqRefl _)).eqTrans (second a b)

theorem at10 (a b c d : PTm n) : Γ ⊢[PRAAx] cell (square a b c d) one zero ≐ c :=
  (entry_congr (second _ _) (.eqRefl _)).eqTrans (first c d)

theorem at11 (a b c d : PTm n) : Γ ⊢[PRAAx] cell (square a b c d) one one ≐ d :=
  (entry_congr (second _ _) (.eqRefl _)).eqTrans (second c d)

theorem of_same {m k : PTm n} (h : Γ ⊢[PRAAx] same A B m k) :
    Γ ⊢[PRAAx] matEq A B m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_rationalEq,subst_same]
  exact rationalEq_of_eq (read h hi hj)

theorem of_entries (h00 : Γ ⊢[PRAAx] cell A zero zero ≐ cell B zero zero)
    (h01 : Γ ⊢[PRAAx] cell A zero one ≐ cell B zero one)
    (h10 : Γ ⊢[PRAAx] cell A one zero ≐ cell B one zero)
    (h11 : Γ ⊢[PRAAx] cell A one one ≐ cell B one one) :
    Γ ⊢[PRAAx] matEq A B two two :=
  of_same (GaussianSmallTables.same_of_cells h00 h01 h10 h11)

#print axioms pair_code
#print axioms square_code
#print axioms at00
#print axioms at11
#print axioms of_entries

end LeanProofs.IPRA.Analysis.RationalTwoByTwo
