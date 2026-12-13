import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartOriginal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorObservations

/-! Use the original deterministic radix at both precisions. Only
coordinate displacement, integer proximity of the fine power sums
and the mixed probes are required in addition to the original Gram
data. There is no second marking or separation test. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeChart (coarse horizon labels subst_labels resolution request
  integerMoments rounded_refinement)
open TerminalGeneratorBounds (factor)
open TerminalGeneratorImages (images)
open TerminalGeneratorObservations (comparisonRows at_image)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tuple_labels (A X Y m k R q H Q : PTm n)
    (ha : Γ ⊢[PRAAx] A ≐ TerminalGeneratorImages.images X m k R q)
    (h : Γ ⊢[PRAAx] comparisonRows X Y m k (TerminalGeneratorBounds.factor k R q * resolution m H Q)) :
    Γ ⊢[PRAAx] labels A (TerminalGeneratorImages.images Y m k R q) m (resolution m H Q) := by
  ipra_rw [ha] using [subst_labels]
  have u : Γ ⊢[PRAAx] le one (resolution m H Q) :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  unfold labels
  ipra_enter [hi] with [u,h]
  ipra_scope i sh Δ shifting [X,Y,m,k,R,q,H,Q]
  exact at_image X' Y' m' k' R' q' (resolution m' H' Q') i u hi h

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

theorem tuple_columns (N x X Y k R q H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (hi : Γ ⊢[PRAAx] integerMoments (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q) (scalarAt a.degree x)
      (horizon (coarse (scalarAt U x) (scalarAt a.degree x)) (scalarAt a.degree x))
      (request (scalarAt U x) (scalarAt a.degree x) H Q))
    (ht : Γ ⊢[PRAAx] probesNeeded s P τ h r a g w (coarse U a.degree) N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have b := tuple_labels _ _ _ _ _ _ _ _ _ ha he
  have t := rounded_refinement _ _ _ _ _ _ (TerminalGeneratorImages.count Y (scalarAt a.degree x) k R q) b (le_refl _) hi
  exact refined_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hf hg t ht

#print axioms tuple_labels
#print axioms tuple_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
