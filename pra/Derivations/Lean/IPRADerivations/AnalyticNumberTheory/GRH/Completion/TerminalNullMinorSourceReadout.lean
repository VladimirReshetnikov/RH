import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherentLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherentValue

/-! Obtain the coefficient formula with only the common dimensions and
agreement of the scalar matrices on the selected addresses. -/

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

theorem coherent_sample (T D Z Q Y G C m N z : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N) :
    Γ ⊢[PRAAx] evaluate (image T D Q Y G C m N) z ≐
      directions (sample T Q (succ (degree T D Q)) z) D Z Q :=
  (MonomialValue.image_product Y G C m Q N _ _ _ z (coherent_layout _ _ _ _ _ _ _ _ _ a h)).eqTrans
    (coherent_product T D Z Q Y G C m N (succ (degree T D Q)) z Q a h (le_refl Q)).eqSymm

theorem coherent_samples (T D Z Q Y G C m N H : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N) :
    Γ ⊢[PRAAx] matchesGrid T D Z Q (succ (degree T D Q)) (image T D Q Y G C m N) H := by
  unfold matchesGrid
  ipra_enter [_hs] with [h,a] using [subst_coherent,subst_setup,subst_degree,subst_image]
  exact coherent_sample _ _ _ _ _ _ _ _ _ _ a h

theorem coherent_coefficient (T D Z Q Y G C m N e : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    let d := degree T D Q
    Γ ⊢[PRAAx] exponentCoefficient (image T D Q Y G C m N) (d * pw (succ d) (volume Q N m)) e ≐
      coefficients T D Z Q (succ d) e :=
  exact_coefficient T D Z Q _ _ _ _ a ok (MinorSubst.slot_image_length Y G C m Q N _ _ _)
    (GaussianRationalHorner.canonical_congr (MinorSubst.slot_image_coefficient Y G C m Q N _ _ _ e)
      (GaussianRationalFiniteSum.sum_canonical _ _ _))
    (coherent_samples _ _ _ _ _ _ _ _ _ _ a h)

#print axioms coherent_sample
#print axioms coherent_samples
#print axioms coherent_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
