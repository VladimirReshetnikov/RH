import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicRankCases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitDualAction

/-! # Test a dual action at the primes and rank of the ordinary query

The supply guard fixes the residue prime and the numerical range.
The marked chart and its counts supply the dimension comparison.
Only the two transports and their adjoint law concern the action
on residue coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (readCount state space transports adjointOn)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment (matrices matrixLaws_of_adjoint)
open SpreadLinkLabels (labels)
open SpreadLinkFilling (bessel range)
open SpreadRamifiedOrbit (atPrime check_from_matrices)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

theorem orbit_of_supply (r : Request) (t : PTm 1) (c : Charts) (O : OrbitTests 1)
    (C E L P U inv F save load : PTm 2) (G H A N m s v y u K w x D J z t₀ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let σ := r.movingInputs
    let X := cutoffCoordinate
    let j := movingOrder t
    let b := cofinalBase σ X j
    let M := progressionModulus σ.leftModulus σ.twist X
    let W := windowWidth σ X j
    let q := first σ.twist M b W
    let p := second σ.twist M b W
    let f := fullCount (num 18480) X
    let ρ := rank (nearRank X)
    let T := { O with level := sourceRank X }
    let R := atPrime T q ρ
    let B := matrices C E
    let a := space q R.dimension z
    let S := R.assigned B U G H A N m s b y q ρ f (state q R.dimension (pw q ρ) a) t₀
    let i := S.selected U G H A N m s b y
    let J₀ := bessel q p T.level f ρ D
    let step := dimensionStep σ j c N s v D J
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q R.dimension f u a ⟶ transports inv E P N q R.dimension f u a ⟶
      adjointOn L P N q R.dimension f a ⟶
      (S.screened B.tests readCount).rankCases U F G H A N m s v b y K w (J₀*s) q ρ f
        (labels save load S.fixer S.scalar (pw (q*p) f*J₀) N
          (pairT i S.fixerArg) S.testArg x) ⟶
      ((S.screened B.tests readCount).withPieces F s K w).check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ T R B a S i J₀ step
  have clocks := clocks_of_supply r t hN
  have field := (fields_of_supply r t hN).andE₁
  have bounds : [r.supplyGuard t] ⊢[PRAAx] range b q p (fieldPrime σ j) T.level f ρ := by
    unfold f
    rw [← query_modulus r]
    exact clocks.andE₁.andE₁
  have dim := dimension_of_clocks σ j c N s v D J (query_modulus r) clocks
  ipra_enter [geom,counts,hs,hp,left,right,adj,cases] with [field,bounds,dim]
  exact check_from_matrices (T := T) (U := U) (inv := inv) (C := C) (E := E) (F := F)
    (save := save) (load := load) (x := x) (z := z) (t := t₀) (G := G) (A := A)
    (m := m) (y := y) (K := K) (w := w) (u := u) (N := N) (v := v) (D := D) (J := J)
    hs hp field bounds ((dim.impE geom).impE counts)
    (matrixLaws_of_adjoint field.andE₁ left right adj) cases

#print axioms orbit_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
