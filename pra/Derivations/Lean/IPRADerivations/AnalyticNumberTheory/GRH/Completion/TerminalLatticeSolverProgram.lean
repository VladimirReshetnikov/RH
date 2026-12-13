import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotTrace

/-! An exact recurrence for the generator traces replaces the separate
integral coefficient premise of the mixed trace column test. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel subst_hankel subst_nonsingular)
open TerminalStandardBasis (simple)
open TerminalTraceRecovery (modulus subst_modulus)
open TerminalLatticeChart (recurs)
open TerminalLatticeDescent (loss probes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def recurrenceNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  let t := scalarAt T z
  let Y := hankel t m
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    recurs t m (loss (var 0) Y m) ⋏ probes (var 0) Y (chargedAction s τ h r a (var 0) z) m)

theorem all_recurrence_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ modulus (scalarAt T x) (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] recurrenceNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a T)))) N x := by
  refine all_trace_columns _ _ _ _ _ _ _ _ _ _ _ hm hn ?_
  unfold traceNeeded
  ipra_enter [hi,hp,bad] with [hm,hn,hf] using [subst_scalarAt,subst_nonsingular,subst_modulus]
  ipra_scope p sh Δ shifting [x]
  have u := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  refine .andI ?_ u.andE₂
  change Δ ⊢[PRAAx] TerminalLocalCompanion.rows p
    (TerminalCrossScalar.rows (scalarAt a.modulus x') (scalarAt a.degree x')) (scalarAt a.degree x')
  ipra_rw [hf] using [TerminalLocalCompanion.subst_rows,TerminalCrossScalar.subst_rows]
  exact TerminalLatticeSolver.trace_rows _ _ _ hp hm hn u.andE₁

#print axioms all_recurrence_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
