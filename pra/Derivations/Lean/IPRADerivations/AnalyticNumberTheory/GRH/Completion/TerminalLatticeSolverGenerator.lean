import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxProgram

/-! Both versions of the determinant test use the original generator
grid. Only the mixed trace version needs an extended recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (subst_hankel)
open TerminalTraceRecovery (subst_modulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

open TerminalTraceGenerator (pure regular relation)
open TerminalLatticeChart (generator_extends same_modulus)
open TerminalTraceClock (comparison)

export LeanProofs.IPRA.Analysis.IntegerHankelGenerator (transfer_rank)

theorem generator_columns (N x A V R S : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hu : Γ ⊢[PRAAx] regular A (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] comparison (pure A (scalarAt a.degree x)) V (scalarAt T x)
      (scalarAt a.degree x) (scalarAt a.degree x + scalarAt a.degree x) R S)
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation A (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] recurrenceNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a T)))) N x :=
  all_recurrence_columns _ _ _ _ _ _ _ _ _ _ _ hm (transfer_rank _ _ _ _ _ _ hr hu hc)
    (hf.eqTrans (same_modulus _ _ _ (generator_extends _ _ _ _ _ _ hr hc))) ht

theorem generator_residues (N x A V R S : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hu : Γ ⊢[PRAAx] regular A (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] comparison (pure A (scalarAt a.degree x)) V (scalarAt T x)
      (scalarAt a.degree x) (scalarAt a.degree x + scalarAt a.degree x) R S)
    (ht : Γ ⊢[PRAAx] residuesNeeded s P τ h r a g w (observationProgram a T) (traceLoss a T) N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a T))) N x :=
  all_hankel_residues _ _ _ _ _ _ _ _ _ _ _ hm (transfer_rank _ _ _ _ _ _ hr hu hc) ht

#print axioms transfer_rank
#print axioms generator_columns
#print axioms generator_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
