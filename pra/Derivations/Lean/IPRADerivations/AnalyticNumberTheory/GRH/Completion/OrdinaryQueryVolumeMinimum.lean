import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryVolumeTransfer

/-! # Replacing an arbitrary volume row by its exact minimum

At fixed parameters the computed volume row succeeds whenever any
volume row succeeds. Conversely it supplies all local gain tests.
Both directions keep the original prime range, powers and heights. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (prime_majorant_iff)
open TerminalIndexNorm (exactVolume exact_volume_le
  norm_column_mono chart_fees_mono)
open TerminalIndexStack (powerBasis)
open TerminalSourceCredit (count)

variable {M : PRAModel} {x : M.V}

theorem exact_volume_tests_iff (gen : Generated M x) (q : Request) (m P τ d r U : PTm 1)
    (a : TerminalCorrectedGram.Data 1) (G : ZB) (g v : PTm 1) :
    exactVolumeTests q m P τ d r U a G g v (theory M x) ↔
      ∃ V, multiplierTests q m P τ d r U a G V g v (theory M x) := by
  let z := principalData q q.tailOrder (succ m)
  let A := exactVolume z (succ P) τ d r a G g v U
  constructor
  · intro test
    exact ⟨A,multiplier_of_exact_volume q m P τ d r U a G g v test⟩
  · rintro ⟨V,hd,hr,rv,fit,he,copies,hn,hg,hv,log,fees,gains⟩
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let N := count z + succ (denominatorOf (scalarPower U (succ P)))
    have low := (prime_majorant_iff gen A V N).mpr (fun p hi hp =>
      exact_volume_le z (succ P) τ d r a G V g v U (powerBasis a.degree) p he hp (gains p hi hp))
    have small := norm_column_mono gen A V v (a.degree*succ P) a.degree N he low
    refine ⟨hd,hr,rv,fit,he,copies,hn,hg,hv,log,?_⟩
    ipra_derive [fees,small]
    exact chart_fees_mono s t (succ m) I a.columnCount N _ _ z (succ P) τ d r a G A V g v
      (powerBasis a.degree) (ZT.ofNat zero) (ZT.ofNat zero) small fees

#print axioms exact_volume_tests_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
