import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceExact

/-! Identify the actual polynomial of the common slot substitution with
the sampled directions at every Gaussian point, and hence on every finite grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open MinorSubst (slotImage subst_slotImage volume subst_volume)
open GaussianRationalHorner (evaluate subst_evaluate canonical)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorAxis (directions subst_directions setup subst_setup)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (T D Q : PTm n) := traceHeightSum (targets T D Q) (width D Q) (width D Q)
ipra_subst degree

def image (T D Q Y G C m N : PTm n) :=
  slotImage Y G C m Q N (sites T D Q) (targets T D Q) (width D Q)
ipra_subst image

def layout (T D Q N : PTm n) :=
  slotLayout Q N (sites T D Q) (targets T D Q) (width D Q)
ipra_subst layout

theorem image_at (T D Z Q Y G C m N z : PTm n)
    (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) (a : Γ ⊢[PRAAx] layout T D Q N) :
    Γ ⊢[PRAAx] evaluate (image T D Q Y G C m N) z ≐
      directions (sample T Q (succ (degree T D Q)) z) D Z Q :=
  (MonomialValue.image_product Y G C m Q N _ _ _ z a).eqTrans
    (shared_product T D Z Q Y G C m N (succ (degree T D Q)) z Q h (le_refl Q)).eqSymm

theorem image_grid (T D Z Q Y G C m N H : PTm n)
    (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) (a : Γ ⊢[PRAAx] layout T D Q N) :
    Γ ⊢[PRAAx] matchesGrid T D Z Q (succ (degree T D Q)) (image T D Q Y G C m N) H := by
  unfold matchesGrid
  ipra_enter [_hs] with [h,a] using [subst_shared,subst_layout,subst_degree,subst_image]
  exact image_at _ _ _ _ _ _ _ _ _ _ h a

#print axioms image_at
#print axioms image_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
