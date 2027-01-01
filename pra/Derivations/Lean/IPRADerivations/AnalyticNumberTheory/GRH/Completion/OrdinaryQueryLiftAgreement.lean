import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairTwoPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightPoint

/-! # Agreement of lifts from two last rows

Each row retains its own support bound. The class comparison pads the
two inputs at their joint cutoff. Both use the same integral multiplier
at the two principal primes. -/

set_option autoImplicit false
set_option maxHeartbeats 8100000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrincipalSlots (first second third degree groupSize groupRow unitRow conjugate
  extensionRank liftCutoff liftRows liftBody liftBody_point)
open RationalDoubleCoset (codeRows codeIndex two_prime_pair_right)
open RationalNormRows (lastRows)

theorem dominatesAt.lift_agree_right {M : PRAModel} {z : M.V} {x b j r i k l : PTm 1}
    (hi : dominatesAt M z x)
    (cover : LiftCovered M z b x)
    (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
    (hk : lt k (groupSize x) ∈ theory M z)
    (eq : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
      inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z) :
    (inst2 (liftBody b x j b (groupRow x k)) i (var 0) ≐
      inst2 (liftBody b x r b (groupRow x k)) l (var 0)) ∈ theory M z := by
  rw [liftBody_point,liftBody_point] at eq ⊢
  obtain ⟨ht,rank⟩ := mem_and_iff.mp hi.lift_tag
  have v := hi.lift_point hj (hi.group_point g) (unit_point M z x)
  have test := fun {u v} => hi.rank_family.rank_pair_matches_iff (L := liftRows) (P := liftRows)
    (D := liftCutoff b x j) (A := liftCutoff b x r) (t₁ := u) (t₂ := v) ht rank
  have hit := (hi.lift_match_iff cover hj hr g h).mpr eq
  have f := (test v (hi.lift_point hr (hi.group_point h) (unit_point M z x))).mp hit
  have aux := hi.group_point hk
  refine hi.rank_code_congr ht ?_ b
  apply (test (hi.lift_point hj (hi.group_point g) aux) (hi.lift_point hr (hi.group_point h) aux)).mpr
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let V := nearRank X*(num 5*U)
  have bd := hi.principal_parameters.1
  have pq := hi.principal_parameters.2.1
  have n := hi.third_prime
  have norm := hi.principal_norm
  dsimp only at norm
  ipra_derive [bd,pq,n,norm,mk := hi.lift_marks,ix := hi.group_integral hk,v,f]
  have tr := trace_basis_at_level _ X (rank_twist_at x)
  exact two_prime_pair_right (R := codeRows) (U := U) (V := V) (h := degree x)
    (p := inst1 first x) (q := inst1 second x) (N := inst1 third x)
    (B := fstT (lastRow b x j)) (x := sndT (lastRow b x j)) (t := groupRow x i)
    (A := fstT (lastRow b x r)) (y := sndT (lastRow b x r)) (u := groupRow x l)
    (Q := inst1 conjugate x) (J := lastRows (inst1 extraConjugate x) (extensionRank x) (degree x))
    bd.andE₁ bd.andE₂.andE₁ n.andE₁ pq n.andE₂.andE₂
    (tr.weaken (List.nil_subset _)) norm.andE₂ mk ix v f

#print axioms dominatesAt.lift_agree_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
