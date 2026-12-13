import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductFiltered

/-! Read one complete filtered term directly from an indexed table of occurrence records. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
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
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor_positive)
open RationalIntegerNormalization (subst_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recordTerm (p D d N j E X z : PTm n) :=
  filtered p D d N j E X (recJ z) (recT z) (recLen z) (recR z) (recWeight z)
ipra_subst recordTerm [subst_filtered,subst_recJ,subst_recT,subst_recLen,subst_recR,subst_recWeight]

theorem record_term (p D d N j E X J T m R w : PTm n) :
    Γ ⊢[PRAAx] recordTerm p D d N j E X (wordRecord J T m R w) ≐
      filtered p D d N j E X J T m R w := by
  unfold recordTerm
  ipra_rw [recJ_wordRecord,recT_wordRecord,recLen_wordRecord,recR_wordRecord,recWeight_wordRecord]
    using [subst_filtered]

def wordData (p D d N j E X V : PTm n) :=
  pairT (pairT (pairT p D) (pairT d N)) (pairT (pairT j E) (pairT X V))
ipra_subst wordData

def wordBody : PTm 2 :=
  let a := fstT (fstT (var 1 : PTm 2))
  let b := sndT (fstT (var 1 : PTm 2))
  let c := fstT (sndT (var 1 : PTm 2))
  let t := sndT (sndT (var 1 : PTm 2))
  recordTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT t)
    (entry (sndT t) (var 0))

theorem word_body_at (p D d N j E X V i : PTm n) :
    Γ ⊢[PRAAx] inst2 wordBody i (wordData p D d N j E X V) ≐
      recordTerm p D d N j E X (entry V i) := by
  ipra_eval [wordBody,wordData,subst_recordTerm,subst_entry]

#print axioms record_term
#print axioms word_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
