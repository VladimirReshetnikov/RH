import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePrograms

/-! Separate the determinant products and source evaluations in a live word.
Each out-of-range site digit kills the entire padded term. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at subst_choiceData
  tupleBody tupleData tuple_body_at subst_tupleData subst_choiceProduct)
open GaussianRationalProductAlgebra (multiplyBody product_multiply product_zero_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftBody : PTm 3 :=
  let t := var 2
  localLeft (fstT t) (fstT (sndT t)) (var 0) (var 1)

def rightBody : PTm 3 :=
  let t := var 2
  localRight (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)

theorem left_body_at (X D Z s i : PTm n) :
    Γ ⊢[PRAAx] inst3 leftBody s i (programData X D Z) ≐ localLeft X D s i := by
  ipra_eval [leftBody,programData,subst_localLeft]

theorem right_body_at (X D Z s i : PTm n) :
    Γ ⊢[PRAAx] inst3 rightBody s i (programData X D Z) ≐ localRight D Z s i := by
  ipra_eval [rightBody,programData,subst_localRight]

theorem live_digit (X D Z B w s : PTm n)
    (hi : Γ ⊢[PRAAx] lt (digit B w s) (retainedSize D s)) :
    let p := choiceData B w (programData X D Z)
    Γ ⊢[PRAAx] inst2 (choiceBody termBody) s p ≐ qmul (inst2 (choiceBody leftBody) s p)
      (inst2 (choiceBody rightBody) s p) :=
  (choice_body_at _ _ _ _ _).eqTrans ((term_body_at _ _ _ _ _).eqTrans
    ((local_live _ _ _ _ _ hi).eqTrans (qmul_congr
      ((choice_body_at _ _ _ _ _).eqTrans (left_body_at _ _ _ _ _)).eqSymm
      ((choice_body_at _ _ _ _ _).eqTrans (right_body_at _ _ _ _ _)).eqSymm)))

theorem dead_word (X D Z Q B w s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (off : Γ ⊢[PRAAx] le (retainedSize D s) (digit B w s)) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalTupleExpansion.tupleBody termBody) w (GaussianRationalTupleExpansion.tupleData B Q (programData X D Z)) ≐ qzero :=
  (GaussianRationalTupleExpansion.tuple_body_at _ _ _ _ _).eqTrans (product_zero_at _ _ _ _ hs
    ((choice_body_at _ _ _ _ _).eqTrans ((term_body_at _ _ _ _ _).eqTrans (local_dead _ _ _ _ _ off))))

#print axioms left_body_at
#print axioms right_body_at
#print axioms live_digit
#print axioms dead_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
