import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPrograms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicRankCases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitDualAction

/-! # Test a dual action at the primes and rank of the ordinary query

The supply guard fixes the residue prime and the numerical range.
The marked chart and its counts supply the dimension comparison.
Only the two transports and their adjoint law concern the action
on residue coordinates. A finite listing computes the scalar test
and its labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (space transports adjointOn)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment (matrixLaws_of_adjoint)
open SpreadLinkFilling (bessel range)
open SpreadRamifiedOrbit (check_from_matrices)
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

theorem orbit_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (C E L P U inv F Q : PTm 2) (G H A N m s v y u K w x h J z : PTm 1)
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
    let k := sourceRank X
    let d := k+(two*ρ+one)
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let Z := pw (q*p) f*J₀
    let T := OrbitTests.programs C E U F Q G H A N m s b y K w k q ρ f d z Z x
    let a := space q d z
    let step := dimensionStep σ j c N s v D J
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      T.rankMoments U F G H A N m s v b y K w (J₀*s) q ρ f ⟶ T.check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ k d D J₀ Z T a step
  have clocks := clocks_of_supply r t hN
  have fields := fields_of_supply r t hN
  have field := fields.andE₁
  have bounds : [r.supplyGuard t] ⊢[PRAAx] range b q p (fieldPrime σ j) k f ρ := by
    unfold f
    rw [← query_modulus r]
    exact clocks.andE₁.andE₁
  have dim := dimension_of_clocks σ j c N s v D J (query_modulus r) clocks
  have hM := Common.one_le_mul q p (le_trans Common.one_le_two field.andE₁)
    (le_trans Common.one_le_two fields.andE₂.andE₁)
  have hZ : [r.supplyGuard t] ⊢[PRAAx] le one Z :=
    Common.one_le_mul _ _ (pw_one_le hM f) (Common.one_le_mul _ _ (Common.one_le_succ h) (pw_one_le hM _))
  ipra_enter [geom,counts,order,hs,hp,left,right,adj,cases] with [field,bounds,dim,hZ]
  have lab := OrbitTests.programs_labels C E U F Q G H A m s b y K w k q ρ f d z x hZ order
  let t₀ := Listing.data Z N x
  exact check_from_matrices (T := T) (U := U) (inv := inv) (C := C) (E := E) (F := F)
    (save := Listing.save Q) (load := Listing.load Q) (x := t₀) (z := z) (t := t₀) (G := G) (A := A)
    (m := m) (y := y) (K := K) (w := w) (u := u) (N := N) (v := v) (D := D) (J := J)
    hs hp field bounds ((dim.impE geom).impE counts)
    (matrixLaws_of_adjoint field.andE₁ left right adj) (.andI (.impI lab.wk) cases)

#print axioms orbit_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
