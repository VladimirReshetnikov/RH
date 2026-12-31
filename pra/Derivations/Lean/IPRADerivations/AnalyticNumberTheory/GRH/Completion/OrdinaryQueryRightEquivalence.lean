import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightPoint

/-! # Right translation preserves equivalence of lifted points

The same transport works when the two inputs acquire a common right
factor integral at both principal primes. -/

set_option autoImplicit false
set_option maxHeartbeats 7900000
set_option maxRecDepth 94000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (atLevel trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrincipalSlots (first second third degree groupSize groupRow unitRow liftTag conjugate
  extensionRank liftRows liftCutoff liftArgs)
open RationalDoubleCoset (codeRows threeMarks equivalentAt two_prime_right_equivalent valid_point)
open RationalNormRows (lastRows)
open RationalStarAlgebraTraceForm (basisTraceGram)

def PrincipalSlots.liftEquivalent (b x j i l w : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  let T := atLevel (inst1 rankRequest.movingInputs.twist x) X
  let d := degree x
  let L := fun v => liftArgs b x j (groupRow x v) w
  equivalentAt (.rows threeMarks) liftRows T.E T.a (basisTraceGram T.E T.C d) (extensionRank x)
    d (liftCutoff b x j) (inst1 rankMarks (pairT (liftTag x) x)) (L i) (L l)

open PrincipalSlots (liftEquivalent)

theorem dominatesAt.lift_right_equivalent {M : PRAModel} {z : M.V} {x b j i k l : PTm 1}
    (hi : dominatesAt M z x) (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z)
    (f : liftEquivalent b x j i l (unitRow x) ∈ theory M z) :
    liftEquivalent b x j i l (groupRow x k) ∈ theory M z := by
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let V := nearRank X*(num 5*U)
  have bd := hi.principal_parameters.1
  have pq := hi.principal_parameters.2.1
  have n := hi.third_prime
  have norm := hi.principal_norm
  have v := hi.lift_point hr (hi.group_point g) (unit_point M z x)
  dsimp only at norm
  ipra_derive [bd,pq,n,norm,mk := hi.lift_marks,ix := hi.group_integral h,v,f]
  have tr := trace_basis_at_level _ X (rank_twist_at x)
  exact two_prime_right_equivalent (R := codeRows) (U := U) (V := V) (h := degree x)
    (p := inst1 first x) (q := inst1 second x) (N := inst1 third x)
    (B := fstT (lastRow b x j)) (x := sndT (lastRow b x j)) (t := groupRow x i) (u := groupRow x l)
    (Q := inst1 conjugate x) (J := lastRows (inst1 extraConjugate x) (extensionRank x) (degree x))
    bd.andE₁ bd.andE₂.andE₁ n.andE₁ pq n.andE₂.andE₂
    (tr.weaken (List.nil_subset _)) norm.andE₂ mk ix
    (valid_point (U := extensionRank x) (h := degree x) v) f

#print axioms dominatesAt.lift_right_equivalent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
