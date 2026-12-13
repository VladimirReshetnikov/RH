import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockRecord

/-! Compute the grade and weight tables simultaneously with the
unabridged sum of normalized powers, using the same input records. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerData (p W D V : PTm n) := pairT (pairT p W) (pairT D V)
ipra_subst powerData

def powerBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  powerTerm (fstT x) (sndT x) (fstT y) (entry (sndT y) (var 0))

def selectedBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  selectedValues (fstT x) (sndT x) (fstT y) (entry (sndT y) (var 0))

def powerSum (p W D V T : PTm n) := RationalFiniteSum.sum powerBody T (powerData p W D V)
ipra_subst powerSum [RationalFiniteSum.subst_sum]

def gradeTable (p V T : PTm n) :=
  sequence (selectedGrades (fstT (var 1)) (entry (sndT (var 1)) (var 0))) T (pairT p V)
ipra_subst gradeTable

def selectedTable (p W D V T : PTm n) :=
  sequence selectedBody T (powerData p W D V)
ipra_subst selectedTable

theorem power_body_at (p W D V i : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody i (powerData p W D V) ≐ powerTerm p W D (entry V i) := by
  ipra_eval [powerBody,powerData,subst_powerTerm,subst_entry]

theorem grade_table_at (p V T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (gradeTable p V T) i ≐ selectedGrades p (entry V i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [subst_selectedGrades,subst_entry]

theorem selected_table_at (p W D V T i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (selectedTable p W D V T) i ≐ selectedValues p W D (entry V i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [selectedBody,powerData,subst_selectedValues,subst_entry]

#print axioms power_body_at
#print axioms grade_table_at
#print axioms selected_table_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
