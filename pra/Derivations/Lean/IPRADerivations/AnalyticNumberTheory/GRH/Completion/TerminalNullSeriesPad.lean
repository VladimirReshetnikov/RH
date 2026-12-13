import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesOrder

/-! Put the selected occurrence at the end of a full power block.
All preceding occurrences have already contributed to the rational
multiplier. Their remaining grade and value are zero and one. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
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

def endBlockBody : PTm 2 :=
  let y := sndT (var 1)
  select (eqb (var 0) (fstT (var 1))) (fstT y) (sndT y)

def endBlock (k d z : PTm n) :=
  sequence endBlockBody (succ k) (pairT k (pairT d z))
ipra_subst endBlock

theorem end_block_at (k d z i : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] entry (endBlock k d z) i ≐ select (eqb i k) d z := by
  refine (sequence_decode _ ((succ_monus_succ _ _).eqTrans hi)).eqTrans ?_
  ipra_eval [endBlockBody,subst_select]

theorem end_block_last (k d z : PTm n) : Γ ⊢[PRAAx] entry (endBlock k d z) k ≐ z :=
  (end_block_at _ _ _ _ (le_refl _)).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem end_block_before (k d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (endBlock k d z) i ≐ d :=
  (end_block_at _ _ _ _ (le_of_lt hi)).eqTrans (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hi)))

theorem series_degree_succ (G i : PTm n) :
    Γ ⊢[PRAAx] totalDegree G (succ i) ≐ totalDegree G i + entry G i := by
  simpa only [totalDegree,degree_body_at] using sum_succ' (Γ := Γ) degreeBody i G

theorem end_block_degree (k z : PTm n) :
    Γ ⊢[PRAAx] totalDegree (endBlock k zero z) (succ k) ≐ z := by
  refine (series_degree_succ _ _).eqTrans
    ((congrAdd ?_ (end_block_last _ _ _)).eqTrans (zero_add _))
  apply sum_zero_of_bounded degreeBody
  ipra_enter [hi] using [subst_endBlock]
  rw [degree_body_at]
  exact end_block_before _ _ _ _ hi

theorem end_block_value (k z : PTm n) :
    Γ ⊢[PRAAx] gradeInput (endBlock k one z) (succ k) ≐ z := by
  refine (input_next _ _).eqTrans
    ((congrMul ?_ (end_block_last _ _ _)).eqTrans (one_mul _))
  refine Prf.eqTrans ?_ (prod_one k z)
  apply prod_congr_bounded degreeBody (one : PTm 2)
  ipra_enter [hi] using [subst_endBlock]
  rw [degree_body_at]
  simpa [inst2,one,Syn.shift] using end_block_before _ one (Syn.shift z) _ hi

#print axioms end_block_at
#print axioms end_block_last
#print axioms end_block_before
#print axioms series_degree_succ
#print axioms end_block_degree
#print axioms end_block_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
