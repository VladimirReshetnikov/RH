import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompactShell
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLargeValue

/-! Apply the finite odd Poisson calculation to the original ordinary
selector. This certifies the modulus-one table of the selected prime.
The other characters at the determinant level are separate columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionOddReport

open_ipra
open OrdinaryInvolutionFixedNet (eulerCutoff)
open OrdinaryInvolutionLargeValue (comparisons twistedNode at_failed_node)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionModulusOneNet (test)
open OrdinaryInvolutionReportChoice (choose_report_of_compact)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalSourceFloorEligible (eligible_at_node)
open RHLargeValueNode (largeValueNode)
open RHSourceFloorExclusion (exclusionContext)
open TwistAuditCertificate (passNet)
open TwistChoiceSelection (parameters candidateBit chosen)
open TwistThetaEulerSchedule (finalWidth finalCutoff)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaFixedNetChoice (netData)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryCompactShell (shell_compact)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryReportSchedule (startingWidth tableStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prime found by the original bounded search passes the whole
modulus-one report, with only the numerical grid and stage guards. -/
theorem choose_report (k W H J ks Q L B : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth modulus k H) W)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let Z := eulerCutoff k W
    let U := finalWidth W Z
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    let C := marginAtWidth modulus U (factorHeight H)
    let D := finalCutoff modulus k W Z
    let X := parameters modulus residue (netData J ks net C)
    let P := chosen test D X
    (Γ ⊢[PRAAx] le (tableStage (modulus*U) H) ks) →
    (Γ ⊢[PRAAx] le P D ⋏ (candidateBit P X ≐ one) ⋏ passNet one P J ks net C) := by
  intro Z U net C D X P stage
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have hW : Γ ⊢[PRAAx] le one W := by ipra_le! with [ready] using [startingWidth]
  exact (choose_report_of_compact k W zero zero H J ks Q L B one hk gain ready hQ hL hB hH)
    stage (shell_compact modulus residue k W _ zero _ zero H hm (le_trans (by ipra_le!) hk) hW)

/-- The enlarged report used by the horizontal search is covered. -/
theorem node_comparisons (L H : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] comparisons L H zero zero := by
  let k := num 144*(two*L)
  have hk : Γ ⊢[PRAAx] le one k := by ipra_pos with [hL] using [k]
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have hW : Γ ⊢[PRAAx] le one (startingWidth modulus k (H+num 4)) := by
    unfold startingWidth
    exact le_trans (le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 768)) (le_add_left _ _))
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  exact shell_compact modulus residue k _ _ zero _ zero _ hm hk hW

/-- The two observations at the same failed node, with no additional
analytic input. Their conjunction does not by itself exclude the node. -/
theorem at_node (N y : PTm n) (extra : PTm (n+3)) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    exclusionContext Γ N y one ⊢[PRAAx] largeValueNode N y ⋏ twistedNode N y extra := by
  apply at_failed_node N y zero zero extra hN
  have e := eligible_at_node N y one (le_refl one) hN
  apply node_comparisons
  exact le_trans (by ipra_le!)
    (e.hL.weaken (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)))

#print axioms choose_report
#print axioms at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionOddReport
