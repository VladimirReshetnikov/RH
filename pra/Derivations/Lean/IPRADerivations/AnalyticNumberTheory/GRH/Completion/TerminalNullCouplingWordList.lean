import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPreserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAddress

/-! Evaluate the exponent list of a sparse polynomial on the source variables, independently of its stored vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceWordBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let m := fstT (fstT a)
  let r := sndT (fstT a)
  let P := sndT (var 1)
  pairT zero (SlotEvaluation.term (fstT m) (sndT m) (fstT r) (sndT r)
    (fstT (sndT a)) (sndT (sndT a)) (sndT (fstT (var 1))) (exponent P (var 0)))

/-- Each entry contributes its source monomial once. Repetitions are retained. -/
def wordList (p F S H X d U P : PTm n) :=
  make sourceWordBody (count P) (pairT (SlotEvaluation.point p F S H X (succ d) U) P)
ipra_subst wordList [subst_make,subst_count,SlotEvaluation.subst_point]

def wordValue (p F S H X d U P : PTm n) :=
  eval (pw p (succ H)) F (wordList p F S H X d U P) one
ipra_subst wordValue [subst_eval,subst_wordList]

theorem word_count (p F S H X d U P : PTm n) :
    Γ ⊢[PRAAx] count (wordList p F S H X d U P) ≐ count P :=
  count_make _ _ _

theorem word_term (p F S H X d U P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] term (wordList p F S H X d U P) i ≐
      pairT zero (SlotEvaluation.term p F S H X (succ d) U (exponent P i)) := by
  refine (term_make sourceWordBody _ _ _ hi).eqTrans ?_
  ipra_eval [sourceWordBody,SlotEvaluation.point,params,SlotEvaluation.subst_term,subst_exponent]

theorem word_vector (p F S H X d U P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] vector (wordList p F S H X d U P) i ≐
      SlotEvaluation.term p F S H X (succ d) U (exponent P i) :=
  (congrSnd (word_term _ _ _ _ _ _ _ _ _ hi)).eqTrans (snd_pair _ _)

theorem word_exponent (p F S H X d U P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] exponent (wordList p F S H X d U P) i ≐ zero :=
  (congrFst (word_term _ _ _ _ _ _ _ _ _ hi)).eqTrans (fst_pair _ _)

#print axioms word_count
#print axioms word_term
#print axioms word_vector
#print axioms word_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
