import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedSpectrumScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedTargetColumns

/-! The original tuple displacement already pays the separation and
height used by the spectral test. Only one monic residual per refined
sample is required to recover all integer moments for the local descent. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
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

open TerminalLatticeMixed (spectralDemand rootTests coefficientPacket integer_of_roots)
open TerminalLatticeChart (labelled_gap labelled_height)
open TerminalGeneratorGap (divisor)

def rootPrecision (A m C H Q : PTm n) :=
  spectralDemand m (one+C) (one+H) (divisor Q) (horizon (coarse A m) m) (request A m H Q)
ipra_subst rootPrecision

theorem labelled_integer (A B F m C H Q L : PTm n)
    (hg : Γ ⊢[PRAAx] traces A m H Q L)
    (hb : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length B ≐ m)
    (e : Γ ⊢[PRAAx] labels A B m (resolution m H Q))
    (f : Γ ⊢[PRAAx] coefficientPacket F m C)
    (r : Γ ⊢[PRAAx] rootTests F B m (rootPrecision A m C H Q)) :
    Γ ⊢[PRAAx] integerMoments B m (horizon (coarse A m) m) (request A m H Q) := by
  unfold traces at hg
  ipra_rcases hg as ⟨ha,_,hQ,b,sep,_⟩
  have late : Γ ⊢[PRAAx] lt (two*Q) (resolution m H Q) := le_add_right _ _
  have u := labelled_gap _ _ _ _ _ ha hb hQ sep late e
  have v := labelled_height _ _ _ _ _ (le_trans (Common.one_le_succ _) late) b e
  have hr : Γ ⊢[PRAAx] le one (request A m H Q) := le_trans (by ipra_pos : Γ ⊢[PRAAx] le one (num 8))
    (le_add_right _ _)
  exact integer_of_roots _ _ _ _ _ _ _ _ hb (le_add_right _ _) (TerminalGeneratorGap.positive _ hQ) hr v u f r

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

theorem spectral_columns (N x X Y k R q H Q L F C : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (ha : Γ ⊢[PRAAx] scalarAt U x ≐ TerminalGeneratorImages.images X (scalarAt a.degree x) k R q)
    (he : Γ ⊢[PRAAx] comparisonRows X Y (scalarAt a.degree x) k
      (TerminalGeneratorBounds.factor k R q * resolution (scalarAt a.degree x) H Q))
    (c : Γ ⊢[PRAAx] coefficientPacket F (scalarAt a.degree x) C)
    (d : Γ ⊢[PRAAx] rootTests F (TerminalGeneratorImages.images Y (scalarAt a.degree x) k R q)
      (scalarAt a.degree x) (rootPrecision (scalarAt U x) (scalarAt a.degree x) C H Q))
    (ht : Γ ⊢[PRAAx] targetsNeeded s P τ h r a g w U N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have hi := labelled_integer _ _ _ _ _ _ _ _ hg (TerminalGeneratorImages.count Y (scalarAt a.degree x) k R q)
    (tuple_labels _ _ _ _ _ _ _ _ _ ha he) c d
  exact target_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hf hg ha he hi ht

#print axioms labelled_integer
#print axioms spectral_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
