import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # A separate coefficient for the first diagonal term

Use row zero for gap zero. The corner has coefficient D, the rest of
row zero has coefficient C, and every positive gap has coefficient C+C. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def specialBody : PTm 2 :=
  select (eqb zero (var 0)) (sndT (var 1)) (fstT (var 1))

def initialWeight (T U V : PTm n) := sequence specialBody T (pairT U V)
omit [Coefficients] in
ipra_subst initialWeight [subst_sequence]

omit [Coefficients] in
theorem initial_weight_at (T U V i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (initialWeight T U V) i ≐ select (eqb zero i) V U := by
  refine (sequence_decode specialBody hi).eqTrans ?_
  ipra_eval [specialBody,subst_select,subst_eqb]

omit [Coefficients] in
theorem initial_weight_head (T U V : PTm n) (ht : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] entry (initialWeight T U V) zero ≐ U :=
  (initial_weight_at _ _ _ zero ht).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

omit [Coefficients] in
theorem initial_weight_tail (T U V i : PTm n) (hi : Γ ⊢[PRAAx] lt (succ i) T) :
    Γ ⊢[PRAAx] entry (initialWeight T U V) (succ i) ≐ V :=
  (initial_weight_at _ _ _ _ hi).eqTrans
    (select_zero _ _ _ (eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0.eqSymm))))

def fullGaps (T : PTm n) := sequence (var 0) (succ T) zero
omit [Coefficients] in
ipra_subst fullGaps [subst_sequence]

omit [Coefficients] in
theorem full_gap_at (T i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ T)) :
    Γ ⊢[PRAAx] entry (fullGaps T) i ≐ i := by
  refine (sequence_decode (var 0) hi).eqTrans ?_
  exact .eqRefl _

def diagonalWeights (p F T C D : PTm n) :=
  initialWeight (succ T) (initialWeight T D C) (constantWeights T (coeffAdd p F C C))
omit [Coefficients] in
ipra_subst diagonalWeights [subst_initialWeight,subst_constantWeights,subst_coeffAdd]

theorem diagonal_entry (p F T C D j : PTm n) :
    Γ ⊢[PRAAx] entry (entry (diagonalWeights p F T C D) zero) j ≐
      entry (initialWeight T D C) j :=
  entry_congr (initial_weight_head _ _ _ (Common.one_le_succ T)) (.eqRefl _)

theorem doubled_entry (p F T C D i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i T) (hj : Γ ⊢[PRAAx] lt j T) :
    Γ ⊢[PRAAx] entry (entry (diagonalWeights p F T C D) (succ i)) j ≐ coeffAdd p F C C :=
  (entry_congr (initial_weight_tail _ _ _ _ (Common.succ_le_succ hi)) (.eqRefl _)).eqTrans
    (constant_weight_at _ _ _ hj)

#print axioms initial_weight_at
#print axioms initial_weight_head
#print axioms initial_weight_tail
#print axioms full_gap_at
#print axioms diagonal_entry
#print axioms doubled_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
