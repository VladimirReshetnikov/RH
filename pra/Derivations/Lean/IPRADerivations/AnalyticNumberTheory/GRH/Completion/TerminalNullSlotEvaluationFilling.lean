import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAdjoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFilling

/-! The coefficient evaluation of a whole filling computes its lifted product of minors. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon empty_filling_horizon filling_horizon_succ)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open private fold_zero fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_step (p F S H X T N A r i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A r N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A r r) T) (hi : Γ ⊢[PRAAx] lt i r)
    (ih : Γ ⊢[PRAAx] value p F S H X (succ T) N (fillingPolynomial A (succ T) i)
      (fillingHorizon A (succ T) i) ≐ ReplaySource.filling p F S H X A i) :
    Γ ⊢[PRAAx] value p F S H X (succ T) N (fillingPolynomial A (succ T) (succ i))
      (fillingHorizon A (succ T) (succ i)) ≐ ReplaySource.filling p F S H X A (succ i) := by
  have bounds := filling_column_labels A r N i labels hi
  refine (value_congr p F S H X (succ T) N (fold_succ A (succ T) i) (filling_horizon_succ A (succ T) i)).eqTrans ?_
  refine (adjoin p F S H X T N A i (entry A i) hp hF (MonomialValue.prefix_labels A r N i labels hi) bounds
    (MonomialValue.prefix_room A r T i radix hi)).eqTrans ?_
  have e : Γ ⊢[PRAAx] ReplaySource.filling p F S H X A (succ i) ≐ liftMul p F S H
      (ReplaySource.filling p F S H X A i) (inst2 ReplaySource.fillingBody i (ReplaySource.fillingData p F S H X A)) := by
    unfold ReplaySource.filling liftedProduct liftMul
    exact product_fold_succ ReplaySource.fillingBody _ _ _ _ i (ReplaySource.fillingData p F S H X A)
  refine Prf.eqTrans ?_ e.eqSymm
  have c := minor p F S H X T N (entry A i) hp hF (filling_column_height A r T i radix hi) bounds
  exact product_congr _ _ _ ih (c.eqTrans (ReplaySource.filling_body_at p F S H X A i).eqSymm)

theorem filling_value (p F S H X T N A r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A r N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A r r) T) :
    Γ ⊢[PRAAx] value p F S H X (succ T) N (fillingPolynomial A (succ T) r)
      (fillingHorizon A (succ T) r) ≐ ReplaySource.filling p F S H X A r := by
  ipra_induct_upto r using [subst_value,subst_fillingPolynomial,subst_fillingHorizon,ReplaySource.subst_filling]
  · have e : Γ ⊢[PRAAx] ReplaySource.filling p F S H X A zero ≐ unit (liftPacket p F S H) := by
      unfold ReplaySource.filling liftedProduct
      exact product_fold_zero ReplaySource.fillingBody _ _ _ _ (ReplaySource.fillingData p F S H X A)
    exact (value_congr p F S H X (succ T) N (fold_zero A (succ T)) (empty_filling_horizon A (succ T))).eqTrans
      ((unit_value p F S H X (succ T) N hp hF).eqTrans e.eqSymm)
  · ipra_step [ih,hi] with [hp,hF,labels,radix] using [subst_prime,subst_value,subst_fillingPolynomial,
      subst_fillingHorizon,ReplaySource.subst_filling,subst_columnsLabelRange,subst_traceHeightSum]
    ipra_scope i sh Δ shifting [p,F,S,H,X,T,N,A,r]
    exact filling_step p' F' S' H' X' T' N' A' r' i hp hF labels radix hi ih

#print axioms filling_step
#print axioms filling_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
