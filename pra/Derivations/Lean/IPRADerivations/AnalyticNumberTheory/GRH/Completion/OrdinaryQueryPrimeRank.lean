import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalLevelPrimeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCanonicalPacket

/-! # Prime dimension at both ordinary level primes

The matrix dimension in the query is the prime auxiliary rank. Both
marked packets have vanishing radical sums for every proper width and
every pair of translates. For each exceptional prime one of these same
two places separates the powered orbits in that dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (level_product_bits)
open SelectedLevelFinalPrime (sixteen_of_orig)
open BertrandRank (primeRank)
open Primes (prime)
open ModularArithmetic.GeometricResidues (suitable)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {Γ : List (Fm PTm 1)} (q : Request) (t : PTm 1)

theorem query_base_bits (guard : Γ ⊢[PRAAx] q.supplyGuard t) :
    Γ ⊢[PRAAx] le (cofinalBase q.movingInputs cutoffCoordinate (movingOrder t)) (pw two cutoffCoordinate) := by
  let B := cofinalBase q.movingInputs cutoffCoordinate (movingOrder t)
  have src := (Prf.impI (q.supply_sources t)).ofNil.impE guard
  have large := (Prf.impI (q.supply_large t)).ofNil.impE guard
  have up : Γ ⊢[PRAAx] le B (pw B (num 11)) := le_base_pw (Common.one_le_succ _)
  have h := level_product_bits _ _ _ B B src.andE₁ src.andE₂ large up up
  exact le_trans (le_congr (.eqRefl _) (Common.pw_two B) (le_base_pw Common.one_le_two)) h

theorem query_prime_rank (ℓ : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard t)
    (he : Γ ⊢[PRAAx] prime ℓ) :
    let x := cutoffCoordinate
    let a := firstLevelPrime q.movingInputs x (movingOrder t)
    let b := secondLevelPrime q.movingInputs x (movingOrder t)
    Γ ⊢[PRAAx] (prime a ⋏ prime b) ⋏
      (suitable a (primeRank x) ℓ ⋎ suitable b (primeRank x) ℓ) := by
  let s := q.movingInputs
  have src := (Prf.impI (q.supply_sources t)).ofNil.impE guard
  have pair := level_primes s cutoffCoordinate (movingOrder t) (query_modulus q) src
    guard.andE₂.andE₂ guard.andE₂.andE₁
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [show s.leftModulus = num 18480 from query_modulus q]
    exact dvd_self' (Common.succ_pos (num 18479))
  have h := ((Prf.impI (trace_query_size q t)).ofNil.impE guard).andE₁
  have hx : Γ ⊢[PRAAx] le (num 66) cutoffCoordinate :=
    le_trans (le_of_eq_add (d := num 62435) (by ipra_ring)) h
  exact .andI pair.andE₁ (PrincipalLevelPrimeRank.choose _ _ _ _ _ ℓ hx
    (query_base_bits q t guard) (sixteen_of_orig _ orig) he.andE₁ pair.andE₂.andE₂)

#print axioms query_base_bits
#print axioms query_prime_rank

open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (vanishingRadicals prime_dimension_radicals)
open ModularArithmetic.GeometricResidues (subst_suitable poweredOrbits powered_orbits)
open PrimeRemainderAdmissibleRanks (auxiliaryRank auxiliary_rank_prime auxiliary_rank_odd)
open RationalProjectedEnergy.Regular (Span)
open SpreadSplit.Bessel (dimension_auxiliary marked markedData)

variable (a : Span 1)

theorem query_span_dimension (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    Γ ⊢[PRAAx] (querySpan q a).d ≐ auxiliaryRank cutoffCoordinate := by
  have h := ((Prf.impI (trace_query_size q q.tailOrder)).ofNil.impE guard).andE₁
  have hx : Γ ⊢[PRAAx] le (num 32) cutoffCoordinate :=
    le_trans (le_of_eq_add (d := num 62469) (by ipra_ring)) h
  exact (add_comm _ _).eqTrans (dimension_auxiliary _ hx)

theorem query_span_dimension_prime (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let d := (querySpan q a).d
    Γ ⊢[PRAAx] prime d ⋏ rem d two ≐ one := by
  have h := ((Prf.impI (trace_query_size q q.tailOrder)).ofNil.impE guard).andE₁
  have hx := le_trans (Common.one_le_succ (num 62500)) h
  have eq := query_span_dimension q a guard
  exact .andI (Valuation.prime_congr eq.eqSymm (auxiliary_rank_prime _ hx))
    ((rem_of_eq eq).eqTrans (auxiliary_rank_odd _ hx))

theorem query_span_prime_rank (ℓ : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] prime ℓ) :
    let e := querySpan q a
    Γ ⊢[PRAAx] (prime e.q ⋏ prime e.p) ⋏ (suitable e.q e.d ℓ ⋎ suitable e.p e.d ℓ) := by
  intro e
  have h := query_prime_rank q q.tailOrder ℓ guard he
  refine .andI h.andE₁ ?_
  have eq : Γ ⊢[PRAAx] e.d ≐ auxiliaryRank cutoffCoordinate := query_span_dimension q a guard
  ipra_rw [eq] using [subst_suitable]
  exact h.andE₂

/-- The choice between the two places precedes all three orbit indices. -/
theorem query_powered_orbits (ℓ : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] prime ℓ) :
    let e := querySpan q a
    Γ ⊢[PRAAx] (neg (e.q ≐ ℓ) ⋏ poweredOrbits e.q e.d ℓ) ⋎
      (neg (e.p ≐ ℓ) ⋏ poweredOrbits e.p e.d ℓ) := by
  have h := query_span_prime_rank q a ℓ guard he
  have hd := (query_span_dimension_prime q a guard).andE₁
  ipra_rcases h as ⟨⟨h₁,h₂⟩,good⟩
  ipra_cases good as [left,right] with [h₁,h₂,hd,he]
  · exact .orI₁ (powered_orbits h₁.andE₁ hd he left)
  · exact .orI₂ (powered_orbits h₂.andE₁ hd he right)

theorem query_span_fields (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let e := querySpan q a
    Γ ⊢[PRAAx] SpreadSingular.field e.q e.d ⋏ SpreadSingular.field e.p e.d := by
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have pair := (level_primes q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
    (query_modulus q) src guard.andE₂.andE₂ guard.andE₂.andE₁).andE₁
  have pos := le_trans Common.one_le_two (query_span_dimension_prime q a guard).andE₁.andE₁
  exact .andI (.andI pair.andE₁.andE₁ (.andI pos pair.andE₁))
    (.andI pair.andE₂.andE₁ (.andI pos pair.andE₂))

theorem query_marked_radicals (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let e := querySpan q a
    Γ ⊢[PRAAx] vanishingRadicals marked e.q e.d (markedData e.q e.d) ⋏
      vanishingRadicals marked e.p e.d (markedData e.p e.d) := by
  have h := query_span_fields q a guard
  have hd := (query_span_dimension_prime q a guard).andE₁
  exact .andI (prime_dimension_radicals h.andE₁.andE₂.andE₂ hd)
    (prime_dimension_radicals h.andE₂.andE₂.andE₂ hd)

#print axioms query_span_fields
#print axioms query_span_dimension
#print axioms query_span_dimension_prime
#print axioms query_span_prime_rank
#print axioms query_powered_orbits
#print axioms query_marked_radicals

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
