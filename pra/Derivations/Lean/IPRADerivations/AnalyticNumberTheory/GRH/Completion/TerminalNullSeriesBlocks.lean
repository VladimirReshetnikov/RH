import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPad

/-! Restore the actual power indices. The computed blocks have the
requested last entries and leave the selected sums and products unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endListBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let a := pw (fstT x) (entry (sndT x) (var 0))
  endBlock (pred a) (fstT y) (entry (sndT y) (var 0))

def endList (p J d X i : PTm n) :=
  sequence endListBody i (pairT (pairT p J) (pairT d X))
ipra_subst endList

theorem end_list_at (p J d X i j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (endList p J d X i) j ≐ endBlock (pred (pw p (entry J j))) d (entry X j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [endListBody,subst_endBlock,PTm.subst_pred,subst_entry]

theorem end_list_picked (p J d X i j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] picked p J (endList p J d X i) j ≐ entry X j :=
  (entry_congr (end_list_at _ _ _ _ _ _ hj) (.eqRefl _)).eqTrans (end_block_last _ _ _)

theorem end_list_degree (p J G i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] totalDegree (blockMap blockGrade p J (endList p J zero G i) i) i ≐ totalDegree G i := by
  apply sum_congr_bounded degreeBody degreeBody
  ipra_enter [hj] with [hp] using [Fermat.subst_prime,subst_blockMap,subst_endList]
  rw [degree_body_at,degree_body_at]
  refine (block_grade_at _ _ _ _ _ hj).eqTrans ?_
  ipra_scope j sh Δ shifting [p,J,G]
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (entry J' j))
  exact (congrAp2 (sumF degreeBody) pos (end_list_at _ _ _ _ _ _ hj)).eqTrans (end_block_degree _ _)

theorem end_list_input (p J Z i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gradeInput (blockMap blockProduct p J (endList p J one Z i) i) i ≐ gradeInput Z i := by
  apply prod_congr_bounded degreeBody degreeBody
  ipra_enter [hj] with [hp] using [Fermat.subst_prime,subst_blockMap,subst_endList]
  rw [degree_body_at,degree_body_at]
  refine (block_product_at _ _ _ _ _ hj).eqTrans ?_
  ipra_scope j sh Δ shifting [p,J,Z]
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (entry J' j))
  exact (congrAp2 (prodF degreeBody) pos (end_list_at _ _ _ _ _ _ hj)).eqTrans (end_block_value _ _)

#print axioms end_list_at
#print axioms end_list_picked
#print axioms end_list_degree
#print axioms end_list_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
