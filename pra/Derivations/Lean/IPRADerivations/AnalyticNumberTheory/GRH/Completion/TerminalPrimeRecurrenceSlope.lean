import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceVector

/-! Use one recurrence for the corrected determinant at all primes. Only a single extremal coefficient must pass the local valuation test for the rescaled polynomial to supply a vector witness. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeSpan (recurrence integral_relation charged digitsAt)
open TerminalIndexedMatrix (lift)
open TerminalIndexedValuation (pays)
open TerminalIndexSplit (directPos directNeg directCost chargedAction direct_ratio vectorWitness vector_witness)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalLatticeSlope (test criterion worst)
open TerminalGainPrice (at_variable)
open TerminalLatticeCyclic (vectorEquation)
open TerminalWeightedLocal (coefficients)
open RationalGaussianEmbedding (scalarOne)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1)

def polynomial := recurrence a.F (a.H r) a.degree

def slope (p : PTm 1) :=
  test p (directPos s τ h r p (var 0)) (directNeg s r p (var 0)) (polynomial r a) a.degree

def buffer (p : PTm 1) :=
  ascending (digitsAt p a.F (a.H r) a.degree (directPos s τ h r p (var 0))
    (directNeg s r p (var 0))) a.degree

theorem certified (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (ok : Γ ⊢[PRAAx] slope s τ h r a p) :
    let C := buffer s τ h r a p
    let A := chargedAction s τ h r a p (var 0)
    Γ ⊢[PRAAx] coefficients p scalarOne C a.degree ⋏ vectorEquation C (lift A a.degree) a.degree := by
  intro C A
  have len : Γ ⊢[PRAAx] length a.F ≐ a.degree := sequence_length _ _ _
  have shape := (a.input_at r hm).andE₂
  have gen := charged p a.F (a.H r) _ a.degree _ _ hm len shape.andE₁ shape.andE₂
    (direct_ratio s τ h r p (var 0) hp)
  have eq := integral_relation p a.F (a.H r) _ a.degree _ _ hp hm len shape.andE₁ gen
    ((criterion _ _ _ _ _).iffMpr ok)
  simp only [A,chargedAction,at_variable]
  exact reverse_monic _ _ _ _ hp hm eq

theorem witness (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (ok : Γ ⊢[PRAAx] slope s τ h r a p) :
    Γ ⊢[PRAAx] vectorWitness p (chargedAction s τ h r a p (var 0)) a.degree := by
  have t := certified s τ h r a p hp hm ok
  exact vector_witness _ _ _ _ t.andE₁ t.andE₂

#print axioms certified
#print axioms witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
