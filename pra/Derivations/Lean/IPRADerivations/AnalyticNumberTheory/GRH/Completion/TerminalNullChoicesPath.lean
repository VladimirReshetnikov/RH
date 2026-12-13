import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesDistribute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesStep

/-! The choice expansion computes every cumulative-degree path.
A nonzero starting degree forces every prefix to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def walkPick (f : PTm 3) (M x N R v i : PTm n) :=
  pickSum (walkMatrix f) M i (walkData N R v x)
ipra_subst walkPick

theorem valid_walk (f : PTm 3) (M x A N R v i : PTm n)
    (h : Γ ⊢[PRAAx] rowCoefficients f M x A N)
    (ok : Γ ⊢[PRAAx] digit R v zero ≐ zero) :
    Γ ⊢[PRAAx] pathValue A N R v i (digit R v i) ≐ walkPick f M x N R v i := by
  ipra_induct_upto i using [subst_pathValue,subst_digit,subst_walkPick]
  · ipra_rw [ok] using [subst_pathValue]
    exact (empty_path _ _ _ _).eqTrans (pick_sum_empty _ _ _).eqSymm
  · ipra_step [ih,_hi] with [h] using [subst_pathValue,subst_digit,subst_walkPick,subst_rowCoefficients]
    exact (path_jump_step _ _ _ _ _ _ _ _ h).eqTrans
      ((multiply_congr ih (.eqRefl _)).eqTrans (pick_sum_next _ _ _ _).eqSymm)

theorem invalid_walk (f : PTm 3) (M x A N R v i : PTm n)
    (h : Γ ⊢[PRAAx] rowCoefficients f M x A N)
    (bad : Γ ⊢[PRAAx] neg (digit R v zero ≐ zero)) :
    Γ ⊢[PRAAx] pathValue A N R v i (digit R v i) ≐ scalarZero := by
  ipra_induct_upto i using [subst_pathValue,subst_digit,subst_scalarZero]
  · refine path_value_outside _ _ _ _ _ _ ?_
    ipra_cases (lt_or_le zero (digit R v zero)) as [pos,neg] with [bad]
    · exact lt_congr (zero_mul _).eqSymm (.eqRefl _) pos
    · exact .botE _ (bad.impE (le_antisymm neg (zero_le _)))
  · ipra_step [ih,_hi] with [h] using [subst_pathValue,subst_digit,subst_scalarZero,subst_rowCoefficients]
    exact (path_jump_step _ _ _ _ _ _ _ _ h).eqTrans
      ((multiply_congr ih (.eqRefl _)).eqTrans (multiply_zero_left _))

#print axioms valid_walk
#print axioms invalid_walk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
