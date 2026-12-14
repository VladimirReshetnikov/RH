import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFrequencyDegree
import IPRADerivations.Algebra.FiniteSeries.WordSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients

/-! Assign one coefficient vector to every occurrence of a word in a homogeneous list. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalJetResidueProducts (zero_coordinates_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale_by_zero (q F V : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F zero V ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_scalarVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans ((rem_zero _).eqTrans z.eqSymm)

def frequencyVectorBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  scalarVector (fstT a) (sndT a) (wordFrequency (fstT b) (var 0)) (sndT b)

def frequencyTable (d U q F P V : PTm n) :=
  sequence frequencyVectorBody (FiniteSeries.wordBlock d U) (pairT (pairT q F) (pairT P V))
ipra_subst frequencyTable [subst_sequence,subst_wordBlock]

theorem frequency_table_at (d U q F P V e : PTm n)
    (he : Γ ⊢[PRAAx] lt e (FiniteSeries.wordBlock d U)) :
    Γ ⊢[PRAAx] entry (frequencyTable d U q F P V) e ≐ scalarVector q F (wordFrequency P e) V := by
  refine (sequence_decode frequencyVectorBody he).eqTrans ?_
  ipra_eval [frequencyVectorBody,subst_scalarVector,subst_wordFrequency]

theorem frequency_table_low (d U q F P V h r : PTm n)
    (hpure : Γ ⊢[PRAAx] homogeneous d U P h) (hr : Γ ⊢[PRAAx] le r h) :
    Γ ⊢[PRAAx] wordLow d U q F (frequencyTable d U q F P V) r := by
  unfold wordLow
  ipra_enter [he,w,_hk,low] with [hpure,hr] using
    [subst_word,subst_wordBlock,subst_wordDegree,subst_frequencyTable,subst_homogeneous]
  refine (frequency_table_at _ _ _ _ _ _ _ he).eqTrans ?_
  have z := word_frequency_below _ _ _ _ _ _ hpure w (lt_of_lt_of_le low hr)
  ipra_rw [z] using [subst_scalarVector]
  exact scale_by_zero _ _ _

#print axioms frequency_table_at
#print axioms frequency_table_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
