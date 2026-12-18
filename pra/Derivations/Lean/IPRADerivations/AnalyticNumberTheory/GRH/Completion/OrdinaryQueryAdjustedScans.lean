import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAdjustedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAmbientPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInputScans

/-! # Ordinary queries with input scans and a common filling adjustment

The three approximations refer to the normalized Gaussian input.
The nonzero entry belongs to the original filling. The determinant
comparisons refer to the selected columns after both the local
clearing and the change of filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open RHEndpointUnit (cutoff)

namespace GaussianWitness

structure ScanPlan extends Parameters where
  input : InputScans
  row : PTm 1
  column : PTm 1

variable (u : GaussianWitness) (p : ScanPlan) (y : PTm 1)

def scansAt : Prop :=
  let r := (supplied y).actual cutoff y
  let v := u.seeded r p.extraCopies
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.scanTests r p.input ⋏
    u.data.liveFilling p.row p.column ⋏ (v.preparedInput r).adjustedTests r p.limit p.precision

theorem at_scans (h : u.scansAt p y) :
    let r := (supplied y).actual cutoff y
    let v := u.seeded r p.extraCopies
    (((v.preparedInput r).withAdjustment r).withPrices r p.limit p.precision).generatedAt y := by
  intro r v
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N := le_add_left _ _
  dsimp only [scansAt,generatedAt] at h ⊢
  ipra_rcases h as ⟨scans,live,det⟩
  have raw := v.prepared_raw r (u.seeded_shape r p.extraCopies) (Common.one_le_succ _)
  have inputs := v.inputs_of_ambient r hN (v.moments_of_scans r p.input hN scans)
  exact (v.preparedInput r).generated_of_adjusted r p.limit p.precision hN raw inputs live det

#print axioms at_scans

end GaussianWitness

theorem rh_of_adjusted_scans (u v : GaussianWitness) (p q : GaussianWitness.ScanPlan)
    (h : u.scansAt p cutoff) (k : v.scansAt q (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_generated_source _ _ (u.at_scans p cutoff h) (v.at_scans q (two*cutoff) k)

#print axioms rh_of_adjusted_scans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
