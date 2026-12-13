import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityLimit

/-! Choose the common finite cutoff and clock under the precision binder, obtaining a fixed error envelope at every dyadic sample. -/

set_option autoImplicit false
set_option maxHeartbeats 285000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDiagonal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiNormalizedCofinal (inverseCap)
open TerminalVacuumJacobiSigmaParityRank (count)
open TerminalVacuumJacobiSigmaParityBudget (cutoff)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF)
open TerminalVacuumJacobiSigmaParityPaidTable (inner finitePair)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name square square_bound)
open TerminalVacuumJacobiSigmaParityBridge (depth precision errorCost comparison)
open TerminalVacuumJacobiSigmaParityBalance (prodF leftF balance relation left_name)
open TerminalVacuumJacobiSigmaParityScaled (rawCost scaled)
open TerminalVacuumJacobiSigmaParityTransferSix (total transfer)
open TerminalVacuumJacobiSigmaParityChoices (six finite_name finite_balance)
local notation "mulPair" => TerminalVacuumJacobiSigmaParityBalance.prod
local notation "addPairs" => TerminalVacuumJacobiSigmaParityBalance.lhs
open TerminalVacuumJacobiSigmaParityLimit (cutoffFloor clockFloor envelope estimate)
open TerminalVacuumJacobiSigmaParityFixed (atPoint pairData price)
open TerminalVacuumJacobiSigmaParityTableRow (subst_scalar)
open TerminalVacuumJacobiSigmaParityStability (subst_cost)
open TerminalVacuumJacobiSigmaParityTransferSix (subst_total)
open TerminalVacuumJacobiSigmaCoordinates (subst_halfAddress)
open GaussianNameArithmetic (subst_multiplyData subst_addData)
open TerminalVacuumJacobiChartOverlap (jData)
open TerminalVacuumJacobiPointName (subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst atPoint [jData,TerminalVacuumJacobiPointName.subst_data,subst_halfAddress]
ipra_subst pairData [subst_multiplyData,ZT.subst_add,ZT.subst_sub]
ipra_subst fixed [subst_multiplyData,subst_scalar]
ipra_subst price [subst_cost,subst_scalar,ZT.subst_add,ZT.subst_sub]
ipra_subst inverseCap [TerminalVacuumJacobiOriginApartUniform.cap,pw]
ipra_subst errorCost [GaussianNameBounds.subst_U,subst_scalar]
ipra_subst envelope [subst_total]

def first (B d : PTm n) (a b r s t u v w : ZT n) :=
  let F := fixed B d
  addPairs fixedF (F a b r s) (F t u v w) (F r s v w) (F t u a b)
def second (B d : PTm n) (a b r s t u v w : ZT n) :=
  let F := fixed B d
  mulPair fixedF (F a b v w) (F t u r s)
ipra_subst first [TerminalVacuumJacobiSigmaParityBalance.lhs,TerminalVacuumJacobiSigmaParityBalance.prod,
  subst_multiplyData,subst_addData]
ipra_subst second [TerminalVacuumJacobiSigmaParityBalance.prod,subst_multiplyData]

theorem diagonal (B d : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] GaussianValueNormalizerExtensionality.rawDiagonal
      (leftF fixedF) (TerminalVacuumJacobiSigmaParityBalance.prodF fixedF)
      (first B d a b r s t u v w) (second B d a b r s t u v w)
      (envelope B d a b r s t u v w) := by
  unfold GaussianValueNormalizerExtensionality.rawDiagonal
  ipra_enter with [hB,hd] using [subst_first,subst_second,subst_envelope]
  ipra_scope m sh Δ
  let z := fun (x : ZT n) => x.subst (fun i => var i.succ)
  let T := cutoffFloor (sh B) (sh d) m (z b) (z s) (z u) (z w)
  let j := clockFloor (sh B) (sh d) T m (z a) (z b) (z r) (z s) (z t) (z u) (z v) (z w)
  exact estimate (sh B) (sh d) T m j (z a) (z b) (z r) (z s) (z t) (z u) (z v) (z w)
    hB hd (le_refl _) (le_refl _)

#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityDiagonal
