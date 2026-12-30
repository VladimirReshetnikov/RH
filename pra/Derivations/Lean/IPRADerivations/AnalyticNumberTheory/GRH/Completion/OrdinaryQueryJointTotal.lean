import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJointCharge

/-! # The exact weighted total of the two fee rows

Test equality only at the primes in the logarithm column.
The same row identity works at every mesh and horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalGaussianEmbedding (scalarOne)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (Scale total total_combine total_eq_in_model)
open TerminalCorrectedGram (Data)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)

variable {M : PRAModel} {x : M.V} {S : Scale} {j l : PTm 1}

theorem joint_total (gen : Generated M x) (hw : S.w = column j l)
    (z : SourceData) (P τ d r : PTm 1) (a : Data 1) (G : ZB) (g v U : PTm 1)
    (he : le one a.degree ∈ theory M x) :
    let V := exactVolume z P τ d r a G g v U
    let R := jointCharge z P τ d r a.degree (scalarPower U P)
    let A := feeRow a.degree P G g
    let B := feeRow a.degree P V v
    ZT.eq (total S R) (total S B + ZT.ofNat (a.auxiliary r)*total S A) ∈ theory M x := by
  intro V R A B
  have joint := total_eq_in_model gen hw R (SignedPrimeHeight.combine B A (a.auxiliary r)) (by
    intro p _ _
    ipra_derive [he]
    exact joint_charge_eq z P τ d r a G g v U p he)
  ipra_derive [joint]
  exact ZT.eq_trans joint (total_combine S B A (a.auxiliary r))

theorem unit_fee_total (gen : Generated M x) (hw : S.w = column j l)
    (e P : PTm 1) (G : ZB) (he : le one e ∈ theory M x) :
    ZT.eq (total S (feeRow e P G scalarOne)) (total S G) ∈ theory M x := by
  apply total_eq_in_model gen hw
  intro p _ hp
  ipra_derive [he,hp]
  exact unit_fee_at e P G p he hp

#print axioms joint_total
#print axioms unit_fee_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
