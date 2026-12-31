import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCyclicInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSourceComparison

/-! # A source estimate at the measured rank, height and box count

The short columns need only use parameters bounded by the cofinal
rank, the product of conductor and twist, and the initial excess.
The initial rate still uses the common determinant parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE transitive)
open RationalCyclicAction (bound)
open SpreadColumnBasis (sourceBound cyclic_source_le)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalRateCeiling (top bottom)
open TerminalRateCyclicSourceCap (source_fit)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B M L J : PTm 1)

theorem source_rate (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data s x t B zero).base) L) (hj : Γ ⊢[PRAAx] le one J)
    {k h a : PTm 1} (hk : Γ ⊢[PRAAx] le k (data s x t B zero).rank)
    (hh : Γ ⊢[PRAAx] le h ((data s x t B zero).conductor*s.twist))
    (ha : Γ ⊢[PRAAx] le a (x*(data s x t B zero).base)) :
    let f := (data s x t B zero).placeCount
    let r := rate s x t M L J
    Γ ⊢[PRAAx] rationalLE (bound (natCode (sourceBound k f h a)) f)
      (ratio (top J r) (bottom J r)) := by
  ipra_rcases source_fit s x t B zero srcF srcG large hB as ⟨_,_,_,_,_,base,_⟩
  exact transitive (cyclic_source_le base hk hh ha)
    (cyclic_bound s x t B M L J srcF srcG large hB hM horizon hj)

#print axioms source_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
