import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftModelImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedImage

/-! # Every path of the sampled program respects the flag spaces

Use the original observation at every edge. The width-one source
reads a segment of a rational frame column, and the seed injection
is applied by the first transition. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Signum (sg_zero)
open GaussianMatrixEnergy (initial_dim_at initialDim)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArithmetic (select_zero)
open SpreadCodedMatrixAlgebra (matId subst_matId)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (observationInput info)
open TerminalTraceGram (Data)

variable {M : PRAModel} {z : M.V} (b : Samples) (s : Inputs) (x t D : PTm 1)

def columnProgram (W : PTm 1) (F : Program) (Y c a : PTm 2) :=
  (b.startProgram s x t D W F).fromColumn Y c a

private theorem initial_projection {Γ : List (Fm PTm 1)} (size : PTm 2) (o : PTm 1) :
    Γ ⊢[PRAAx] inst2 (levelProjector size) zero o ≐
      matId (inst2 (initialDim widthProgram size) zero o) := by
  rw [initial_dim_at]
  ipra_rw [select_zero _ _ _ sg_zero] using [subst_matId]
  exact levelProjector_zero size o

theorem column_paths (W : PTm 1) (F : Program) (Y c a : PTm 2)
    (B K L J R t₀ a₀ i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (gen : Generated M z)
    (hw : (W ≐ one) ∈ theory M z)
    (srcF : source s.leftModulus s.twist ∈ theory M z)
    (srcG : source s.rightModulus s.twist ∈ theory M z)
    (six : dvd (num 6) s.leftModulus ∈ theory M z)
    (large : le (cutoffWithPlaces s t) x ∈ theory M z) :
    let f := b.columnProgram s x t D W F Y c a
    let p := adjusted s x t B D K L
    let o := observationInput t₀ a₀ x J R p.y i l h V (info d A T (var 0))
    f.carriesAll (levelProjector (queryReader W)) o p.k ∈ theory M z := by
  intro f p o
  refine (b.startProgram s x t D W F).column_carries_all (levelProjector (queryReader W))
    Y c a o p.k gen ?_ ?_
  · ipra_derive []
    exact initial_projection (queryReader W) o
  · intro path _ j hj
    ipra_derive [hw,srcF,srcG,six,large,hj]
    exact b.start_carries s x t D F W B K L j J R path t₀ a₀ i l h V d A T
      hw srcF srcG six large hj

#print axioms initial_projection
#print axioms column_paths

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples
