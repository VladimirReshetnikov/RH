import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPlaceFunctions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCanonicalPacket

/-! # Ordinary one-place projectors with the marked function fixed

Both primes use the same bounded program for the marked function.
Only the allowed function and its budget need to be supplied at each
prime. These tests certify ranks and impose no determinant costs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (budget)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple (total)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (allowedMass marked markedData marked_budget)

structure AllowedFunction where
  body : PTm 2
  args : PTm 1

namespace AllowedFunction

variable (c e : AllowedFunction) (r : Request) (w : RegularWitness)

def functions (p d : PTm 1) : PlaceFunctions :=
  ⟨c.body,marked,c.args,markedData p d⟩

def test (p d : PTm 1) :=
  let x := cutoffCoordinate
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let M := rootModulus r.movingInputs x
  budget c.body (total p d one) c.args (allowedMass p ρ k M)

theorem tests {Γ : List (Fm PTm 1)} {p d : PTm 1}
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)))
    (hm : Γ ⊢[PRAAx] le one (rootModulus r.movingInputs cutoffCoordinate))
    (eq : Γ ⊢[PRAAx] d ≐ dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate))
    (h : Γ ⊢[PRAAx] c.test r p d) :
    Γ ⊢[PRAAx] (c.functions p d).tests r p d :=
  .andI h (marked_budget hp hd hm eq)

def projectors : PlacePair :=
  let a := querySpan r w.projection.span
  (c.functions a.q a.d).projectors (e.functions a.p a.d) r w

theorem both (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := querySpan r w.projection.span
    let Γ := [r.supplyGuard r.tailOrder]
    (Γ ⊢[PRAAx] c.test r a.q a.d) → (Γ ⊢[PRAAx] e.test r a.p a.d) →
    (Γ ⊢[PRAAx] (c.projectors e r w).tests r w) := by
  intro a Γ left right
  have link := link_with_fields r r.tailOrder (piStep r.movingInputs) (rootScale r.movingInputs) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have lo := link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.andE₁
  have b := (bessel_level_of_supply r r.tailOrder lo).andE₂
  exact PlaceFunctions.both (c.functions a.q a.d) (e.functions a.p a.d) r w hN
    (c.tests r link.andE₁.andE₁ b.andE₂.andE₁ b.andE₁ (add_comm _ _) left)
    (e.tests r link.andE₁.andE₂ b.andE₂.andE₁ b.andE₁ (add_comm _ _) right)

theorem ranks (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := querySpan r w.projection.span
    let Γ := [r.supplyGuard r.tailOrder]
    (Γ ⊢[PRAAx] c.test r a.q a.d) → (Γ ⊢[PRAAx] e.test r a.p a.d) →
    (Γ ⊢[PRAAx] localRanks r w ((c.projectors e r w).seeds r w)) := by
  intro _ _ left right
  exact PlacePair.ranks r (c.projectors e r w) w hN (c.both e r w hN left right)

#print axioms ranks

end AllowedFunction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
