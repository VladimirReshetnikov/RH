import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassTransfer
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # A signed prime estimate at a model-dependent mesh

At the ordinary cutoff, the logarithm scale and the lower bounds
on the observation mesh and horizon may depend on the generated model and point.
A third of one loss unit pays for changing the mesh. The signed prime comparison
may use the remaining `32/3` units. Only the comparison at the original cutoff remains to be proved. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces totalPlaceCount)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalGainScalarClockBounds (mesh horizon)
open TerminalJoinNearBound (loss)

variable {Γ : List (Fm PTm 1)}

/-- Schedule a common mesh above both requested floors. -/
def signedMeshTest (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t B M₀ L₀ : PTm 1) :=
  let x := cutoffCoordinate
  let cfg := atNear s x t
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  TerminalRateClassTransfer.test s x t B (mesh cfg u c M₀) (horizon cfg u c M₀ L₀)
    (num 3) (num 32 * loss s x t B)

private theorem eleven_units {a b w : PTm 1}
    (h : Γ ⊢[PRAAx] le (num 3*num 3*a) (num 3*num 3*b+num 3*(num 32*w)+num 3*w)) :
    Γ ⊢[PRAAx] le a (b+num 11*w) := by
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 8))
  ipra_le sl h

/-- A ten-unit scalar bound works for every pair of observation floors. -/
theorem signed_mesh_of_scalar (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t B M₀ L₀ : PTm 1)
    (oneRight : s.rightModulus = one)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] scalarAtCutoff s t B) : Γ ⊢[PRAAx] signedMeshTest s t B M₀ L₀ := by
  have clock := TerminalGainScalarCofinalClock.scheduled s cutoffCoordinate t M₀ L₀
    src.andE₁ src.andE₂ large
  apply (TerminalRateClassTransfer.transfer_both s cutoffCoordinate t B _ _
    (num 3) (num 32 * loss s cutoffCoordinate t B) oneRight src.andE₁ src.andE₂ large hB
    clock.andE₂.andE₂).2
  let x := cutoffCoordinate
  change Γ ⊢[PRAAx] le (TerminalJoinNearBound.left s x t B)
    (TerminalJoinNearBound.right s x t B+num 10*loss s x t B) at h
  ipra_le 9 * sl h + 3 * sl (zero_le (loss s x t B))

theorem scalar11_of_signed_mesh (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t B M₀ L₀ : PTm 1)
    (oneRight : s.rightModulus = one)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (price : Γ ⊢[PRAAx] signedMeshTest s t B M₀ L₀) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t B := by
  have clock := TerminalGainScalarCofinalClock.scheduled s cutoffCoordinate t M₀ L₀
    src.andE₁ src.andE₂ large
  exact eleven_units (TerminalRateClassTransfer.transfer s cutoffCoordinate t B _ _
    (num 3) (num 32 * loss s cutoffCoordinate t B) oneRight src.andE₁ src.andE₂ large hB
    clock.andE₂.andE₂ price)

def signedPrimeModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    r.cofinalGuard r.tailOrder ∈ theory M x →
    ∃ B M₀ L₀ : PTm 1, le one B ∈ theory M x ∧
      signedMeshTest r.movingInputs (movingOrder r.tailOrder) B M₀ L₀ ∈ theory M x

theorem query_right_modulus (r : Request) : r.movingInputs.rightModulus = one := by
  simp only [Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
    NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]

theorem scalar_models_of_signed (y : PTm 1) (h : signedPrimeModels y) : scalarModels y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  change r.cofinalGuard r.tailOrder ∈ theory M x at guard
  obtain ⟨B,M₀,L₀,hB,price⟩ := h M x gen dom guard
  refine ⟨B,hB,?_⟩
  change scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) B ∈ theory M x
  ipra_derive [price,hB,guard]
  exact scalar11_of_signed_mesh r.movingInputs (movingOrder r.tailOrder) B M₀ L₀ (query_right_modulus r)
    (r.cofinal_source r.tailOrder).wk.wk guard.andE₂ hB price

theorem rh_of_signed_prime_at_cutoff (h : signedPrimeModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_at_cutoff (scalar_models_of_signed cutoff h)

#print axioms rh_of_signed_prime_at_cutoff
#print axioms signed_mesh_of_scalar
#print axioms scalar11_of_signed_mesh
#print axioms scalar_models_of_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
