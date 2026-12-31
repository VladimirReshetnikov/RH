import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSelectedStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSourceRate

/-! # The initial rate for every selected image

Compare the measured source with the three parameters of the
cofinal allowance. The rank-one empty shape satisfies all three
inequalities for every admissible orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (observationInput info)
open TerminalLiftResidual (norm)
open TerminalRateCeiling (top bottom)
open TerminalRateCyclicSourceCap (source_fit)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t : PTm 1)

def sourceLimits :=
  let x := cutoffCoordinate
  let z := data S x t one zero
  le w.src.size z.rank ⋏ le w.src.height (z.conductor*z.twist) ⋏ le w.src.box (x*z.base)

theorem seed_limits (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal S t) cutoffCoordinate)
    (hk : w.src.size = one) (hh : w.src.height = one) (ha : w.src.box = zero) :
    Γ ⊢[PRAAx] w.sourceLimits S t := by
  ipra_rcases source_fit S cutoffCoordinate t one zero srcF srcG large (le_refl _) as
    ⟨rank,_,height,_⟩
  dsimp only [sourceLimits]
  rw [hk,hh,ha]
  exact .andI rank (.andI height (zero_le _))

theorem selected_rate (D B M L : PTm 1) (s : Family) (g u : PTm 2)
    (d : Data 1) (A T τ a W J E y i j h U l : PTm 1)
    (srcF : Γ ⊢[PRAAx] source S.leftModulus S.twist)
    (srcG : Γ ⊢[PRAAx] source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal S t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data S cutoffCoordinate t B zero).base) L)
    (hJ : Γ ⊢[PRAAx] le one J) (basic : Γ ⊢[PRAAx] w.basicData)
    (shape : Γ ⊢[PRAAx] w.sourceShape S t D) (lim : Γ ⊢[PRAAx] w.sourceLimits S t)
    (dim : Γ ⊢[PRAAx] s.program.width
      (observationInput τ a W J E y i j h U (info d A T (var 0))) zero ≐ w.sourceWidth)
    (hj : Γ ⊢[PRAAx] lt j (w.selectedRank S t D))
    (hg : Γ ⊢[PRAAx] lt (inst2 g l (var 0)) w.src.classes)
    (hu : Γ ⊢[PRAAx] lt (inst2 u l (var 0)) (w.repeats S t D)) :
    let x := observationInput τ a W J E y i j h U (info d A T (var 0))
    let P := (w.sourceFamily S t D s g u).program
    let r := TerminalLiftCredit.rate S cutoffCoordinate t M L J
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero)
      (ratio (top J r) (bottom J r)) := by
  exact w.selected_start S t D s g u d A T τ a W J E y i j h U l _ srcF.andE₁ basic shape
    dim hj hg hu (TerminalLiftCredit.source_rate S cutoffCoordinate t B M L J srcF srcG large hB hM horizon hJ
      lim.andE₁ lim.andE₂.andE₁ lim.andE₂.andE₂)

#print axioms seed_limits
#print axioms selected_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
