import IPRADerivations.Algebra.FiniteSeries.WordOccurrences
import IPRADerivations.Algebra.FiniteSeries.OccurrenceCount
import IPRADerivations.Algebra.FiniteSeries.OccurrenceProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector

/-! Realize the raw frequency table as a sum over the actual occurrences of its exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same vector is used for all occurrences. It is reduced by scalar
multiplication by one before insertion into a monomial table. -/
def listData (d U q F P V h : PTm n) :=
  pairT (pairT (pairT d U) h) (pairT (pairT q F) (pairT P V))
ipra_subst listData

def plainAddress : PTm 2 := exponent (fstT (sndT (sndT (var 1)))) (var 0)

def degreeAddress : PTm 2 :=
  let a := fstT (var 1)
  FiniteSeries.wordIndex (fstT (fstT a)) (sndT (fstT a)) plainAddress (sndT a)

def listVector : PTm 2 :=
  let b := sndT (var 1)
  scalarVector (fstT (fstT b)) (sndT (fstT b)) one (sndT (sndT b))

theorem plain_address_at (d U q F P V h i : PTm n) :
    Γ ⊢[PRAAx] inst2 plainAddress i (listData d U q F P V h) ≐ exponent P i := by
  ipra_eval [plainAddress,listData,subst_exponent]

theorem degree_address_at (d U q F P V h i : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeAddress i (listData d U q F P V h) ≐
      FiniteSeries.wordIndex d U (exponent P i) h := by
  ipra_eval [degreeAddress,plainAddress,listData,subst_wordIndex,subst_exponent]

theorem list_vector_at (d U q F P V h i : PTm n) :
    Γ ⊢[PRAAx] inst2 listVector i (listData d U q F P V h) ≐ scalarVector q F one V := by
  ipra_eval [listVector,listData,subst_scalarVector]

theorem plain_occurrences_at (d U q F P V h e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] lt e (FiniteSeries.wordBlock d U)) :
    let x := listData d U q F P V h
    Γ ⊢[PRAAx] entry (evalOccurrences plainAddress listVector q F
      (FiniteSeries.wordBlock d U) (count P) x) e ≐ scalarVector q F (wordFrequency P e) V := by
  refine eval_count_at _ _ frequencyBody _ _ _ _ _ _ (pairT P e) _ hq he (scale_by_zero _ _ _) ?_
  ipra_enter [_hi] using [subst_listData]
  refine .andI (list_vector_at _ _ _ _ _ _ _ _) ?_
  ipra_rw [plain_address_at] using [subst_eqb]
  exact frequency_at _ _ _

theorem plain_occurrences (d U q F P V h : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] frequencyTable d U q F P V ≐ evalOccurrences plainAddress listVector q F
      (FiniteSeries.wordBlock d U) (count P) (listData d U q F P V h) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_wordBlock,subst_jetSumData,subst_count,subst_occurrenceData,subst_listData]
  refine (sequence_decode _ hi).eqSymm.eqTrans ?_
  exact (frequency_table_at _ _ _ _ _ _ _ hi).eqTrans
    ((plain_occurrences_at _ _ _ _ _ _ _ _ hq hi).eqSymm.eqTrans (sequence_decode _ hi))

#print axioms plain_address_at
#print axioms degree_address_at
#print axioms list_vector_at
#print axioms plain_occurrences_at
#print axioms plain_occurrences

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
