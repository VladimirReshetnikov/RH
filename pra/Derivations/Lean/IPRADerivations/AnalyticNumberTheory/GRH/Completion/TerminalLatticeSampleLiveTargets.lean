import IPRADerivations.Analysis.Polynomials.Evaluation.RationalCoefficientEvaluation
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLive

/-! A nonzero reading at one label of the compiled pool certifies the
original coefficient list at any mesh. No root separation or accuracy
assumption is needed for this implication. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalLowerBounds (lower norm_positive)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open RationalCoefficientSearch (index selected_of_evaluation)
open TerminalGeneratorProjection renaming target → reading
open TerminalTraceGram (Data)
open TerminalLatticeCyclic (scale_positive)

theorem witness_of_target {n : ℕ} {Γ : List (Fm PTm n)} (F m L u j i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] neg (reading (get (pool F m L u) j) m i ≐ qzero)) :
    Γ ⊢[PRAAx] witness (polynomial L j) m (index (polynomial L j) m) := by
  ipra_rw [pool_at F m L u j] at h using [subst_target,neg]
  have e := unscaled (TerminalLatticeSource.observed F m u) (polynomial L j) m _
    i (scale_positive F (polynomial L j) m) hi
  exact selected_of_evaluation (z := Foundations.MasterCertificate.entry
    (TerminalLatticeSource.observed F m u) i) (.impI (h.wk.impE (e.wk.eqTrans Prf.hyp0)))

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r u i : PTm 1)

theorem live_of_targets (hi : Γ ⊢[PRAAx] lt i a.degree)
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎
      neg (reading (compile a L r u).gamma a.degree i ≐ qzero))
    (v : Γ ⊢[PRAAx] neg (reading (compile a L r u).volume a.degree i ≐ qzero)) :
    Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L) := by
  refine .andI ?_ (witness_of_target a.generator _ L u a.volume _ hi v)
  ipra_cases g as [empty,active] with [hi]
  · exact .orI₁ empty
  · exact .orI₂ (witness_of_target a.generator _ L u a.gamma _ hi active)

theorem live_of_target_bounds (R T : PTm 1) (hi : Γ ⊢[PRAAx] lt i a.degree)
    (hR : Γ ⊢[PRAAx] le one R) (hT : Γ ⊢[PRAAx] le one T)
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎ lower (reading (compile a L r u).gamma a.degree i) one R)
    (v : Γ ⊢[PRAAx] lower (reading (compile a L r u).volume a.degree i) one T) :
    Γ ⊢[PRAAx] liveEntries a L r (gammaIndex a L) (volumeIndex a L) := by
  refine live_of_targets a L r u i hi ?_
    (nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl one) hT v))
  ipra_cases g as [empty,active] with [hR]
  · exact .orI₁ empty
  · exact .orI₂ (nonzero_of_norm_positive _ (norm_positive _ _ _ (le_refl one) hR active))

#print axioms witness_of_target
#print axioms live_of_targets
#print axioms live_of_target_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
