import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceDivisibility

/-! Check a single congruence on the unscaled coefficient selected by the minimum Newton slope. Its success supplies a monic polynomial for the local first vector. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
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

def check (p : PTm 1) :=
  let b := directPos s τ h r p (var 0)
  let d := directNeg s r p (var 0)
  let C := polynomial r a
  let i := worst p b d C a.degree
  lt i a.degree ⟶ divides p (entry C i) b d (monus a.degree i)

theorem check_iff (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (check s τ h r a p) (slope s τ h r a p) := by
  let b := directPos s τ h r p (var 0)
  let d := directNeg s r p (var 0)
  let C := polynomial r a
  let i := worst p b d C a.degree
  have eq := pays_iff p (entry C i) b d (monus a.degree i) hp
  exact .andI (.impI (.impI (eq.wk.wk.iffMpr (Prf.hyp1.impE .hyp0))))
    (.impI (.impI (eq.wk.wk.iffMp (Prf.hyp1.impE .hyp0))))

theorem of_check (p : PTm 1) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (ok : Γ ⊢[PRAAx] check s τ h r a p) :
    Γ ⊢[PRAAx] vectorWitness p (chargedAction s τ h r a p (var 0)) a.degree :=
  witness s τ h r a p hp hm ((check_iff s τ h r a p hp).iffMp ok)

#print axioms check_iff
#print axioms of_check

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
