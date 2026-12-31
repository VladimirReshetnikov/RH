import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGroupBody

/-! # A binary program for the last lift index as the first factor varies

The second input is the generator. The second group factor is a
parameter, so it can equally well be the identity at the two primes. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex pointCode subst_pointCode
  twoPrimeExtension subst_twoPrimeExtension)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (indexMap indexMap_at code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)

namespace PrincipalSlots

def liftBody (b x j B u : PTm 1) : PTm 2 :=
  let s := fun v => inst1 v (var 1 : PTm 2)
  let W := inst1 cutoffCoordinate x
  let U := auxiliaryRank W
  let y := lastRow b x j
  let t := twoPrimeExtension (s U) (s (nearRank W*(num 5*U))) (s (degree x))
    (s (fstT y)) (s (inst1 second x)) (s (sndT y)) (groupBody x) (s u)
  inst2 (indexMap (rankComparison codeRows codeIndex) B (pairT (liftTag x) x))
    (pointCode liftRows (s (liftCutoff b x j)) t) (var 1)

theorem liftBody_point (b x j B u i : PTm 1) :
    inst2 (liftBody b x j B u) i (var 0) =
      code (rankComparison codeRows codeIndex) B (pairT (liftTag x) x)
        (pointCode liftRows (liftCutoff b x j) (liftArgs b x j (groupRow x i) u)) := by
  let body := indexMap (rankComparison codeRows codeIndex) B (pairT (liftTag x) x)
  have sub : inst2 (liftBody b x j B u) i (var 0) =
      inst2 body (pointCode liftRows (liftCutoff b x j) (liftArgs b x j (groupRow x i) u)) (var 0) := by
    change Syn.subst ![i,var 0] (liftBody b x j B u) = _
    simp only [liftBody,subst_inst2,subst_pointCode,subst_twoPrimeExtension,subst_inst1,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
    exact congrArg (fun t => inst2 body (pointCode liftRows (liftCutoff b x j)
      (liftArgs b x j t u)) (var 0)) (groupBody_at x i)
  exact sub.trans (indexMap_at _ _ _ _)

theorem liftBody_at {M : PRAModel} {z : M.V} (b x j B u i : PTm 1) :
    let idx := code (rankComparison codeRows codeIndex) B (pairT (liftTag x) x)
    (inst2 (liftBody b x j B u) i (var 0) ≐ idx (entry b x j (groupRow x i) u)) ∈ theory M z := by
  let body := indexMap (rankComparison codeRows codeIndex) B (pairT (liftTag x) x)
  dsimp only
  rw [liftBody_point,← indexMap_at,← indexMap_at]
  ipra_derive [e := lift_code (M := M) (z := z) b x j (groupRow x i) u]
  exact congrInst2 body e.eqSymm (.eqRefl _)

end PrincipalSlots

open PrincipalSlots (liftBody liftBody_at groupRow groupSize unitRow productIndex)

theorem dominatesAt.lift_body_product {M : PRAModel} {z : M.V} {b x j i k : PTm 1}
    (hi : dominatesAt M z x) (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt k (groupSize x) ∈ theory M z) (B : PTm 1) :
    (inst2 (liftBody b x j B (unitRow x)) (productIndex x i k) (var 0) ≐
      inst2 (liftBody b x j B (groupRow x k)) i (var 0)) ∈ theory M z := by
  have atRank := liftBody_at (M := M) (z := z) b x j B
  ipra_derive [l := atRank (unitRow x) (productIndex x i k),
    r := atRank (groupRow x k) i,c := hi.group_lift_class hr g h B]
  exact l.eqTrans (c.eqTrans r.eqSymm)

#print axioms PrincipalSlots.liftBody_point
#print axioms PrincipalSlots.liftBody_at
#print axioms dominatesAt.lift_body_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
