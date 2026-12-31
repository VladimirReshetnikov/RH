import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDoubleBorder

/-! # The product transport at the final observation rank

Use the last representative as common left factor between the two
extensions. The last mark comes from the level program at the lift
tag and may depend on the entire enlarged rank. -/

set_option autoImplicit false
set_option maxHeartbeats 7900000
set_option maxRecDepth 94000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame atLevel rank_level_for trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrincipalSlots (first second third degree groupSize groupRow productIndex unitRow liftTag
  leftMatrix rightMatrix conjugate extensionRank liftRows liftCutoff liftArgs)
open RationalDoubleCoset (codeRows threeMarks markedSend marked_change_data two_prime_extension_send)
open RationalMatrixAlgebra (identityMat)
open RationalNormRows (lastRows)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {M : PRAModel} {z : M.V} {x i k b j : PTm 1}

theorem dominatesAt.group_lift_send (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) :
    let X := inst1 cutoffCoordinate x
    let T := atLevel (inst1 rankRequest.movingInputs.twist x) X
    let r := extensionRank x
    let d := degree x
    markedSend liftRows threeMarks T.E T.a (basisTraceGram T.E T.C d) r d (liftCutoff b x j)
      (inst1 rankMarks (pairT (liftTag x) x)) (identityMat (r*d))
      (liftArgs b x j (groupRow x (productIndex x i k)) (unitRow x))
      (liftArgs b x j (groupRow x i) (groupRow x k)) ∈ theory M z := by
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let V := nearRank X*(num 5*U)
  have bd := hi.principal_parameters.1
  have pq := hi.principal_parameters.2.1
  have n := hi.third_prime
  have r := hi.lift_tag
  have f := hi.group_product_send zero g h
  have l := hi.last_row hr
  have v := hi.group_point (hi.group_product g h)
  unfold finalPoint Frame.size at l
  unfold auxiliaryPoint at v
  dsimp only
  ipra_derive [bd,pq,n,r,f,l,v]
  have e := rank_level_for cutoffCoordinate first second third conjugate extraConjugate (liftTag x) x r.andE₂
  change _ ⊢[PRAAx] inst1 rankMarks (pairT (liftTag x) x) ≐ _ at e
  refine marked_change_data e ?_
  have alg := (trace_basis_at_level _ X (rank_twist_at x)).andE₂.andE₁.andE₁
  exact two_prime_extension_send (R := codeRows) (U := U) (V := V) (h := degree x)
    (A := leftMatrix x (productIndex x i k)) (C := rightMatrix x (productIndex x i k))
    (p := inst1 first x) (q := inst1 second x) (N := inst1 third x)
    (Q := inst1 conjugate x) (J := zero) (B := fstT (lastRow b x j)) (x := sndT (lastRow b x j))
    (leftMatrix x i) (rightMatrix x i) (leftMatrix x k) (rightMatrix x k)
    (lastRows (inst1 extraConjugate x) (extensionRank x) (degree x))
    (alg.weaken (List.nil_subset _)) bd.andE₁ bd.andE₂.andE₁ n.andE₁ pq
    (Order.ne_symm (Common.ne_of_lt n.andE₂.andE₁)) (Order.ne_symm (Common.ne_of_lt n.andE₂.andE₂))
    l v f

#print axioms dominatesAt.group_lift_send

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
