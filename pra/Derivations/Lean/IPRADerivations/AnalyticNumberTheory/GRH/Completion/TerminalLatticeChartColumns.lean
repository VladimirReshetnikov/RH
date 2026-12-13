import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSurvey
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverGenerator

/-! The generator part of the exceptional-prime test is common to
all primes. Only the mixed traces of the charged element, applied to
the unit vector, remain as prime-dependent probes. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel modulus subst_nonsingular)
open TerminalStandardBasis (simple)
open TerminalLatticeChart (checkedSurvey subst_checkedSurvey survey_rank surveyed generator_extends same_modulus)
open TerminalLatticeDescent (probes)
open TerminalTraceGenerator (relation pure)
open TerminalTraceClock (comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def probesNeeded (N x : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    probes (var 0) (hankel (scalarAt T z) m) (chargedAction s τ h r a (var 0) z) m)

theorem survey_columns (N x A H Q D : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ modulus (scalarAt T x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] checkedSurvey A (scalarAt T x) (scalarAt a.degree x) H Q D)
    (ht : Γ ⊢[PRAAx] probesNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a T)))) N x := by
  have hn := survey_rank _ _ _ _ _ _ hg
  refine all_recurrence_columns _ _ _ _ _ _ _ _ _ _ _ hm hn hf ?_
  unfold recurrenceNeeded
  ipra_enter [hi,hp,bad] with [hn,hg] using [subst_scalarAt,subst_nonsingular,subst_checkedSurvey]
  ipra_scope p sh Δ shifting [x,A,H,Q,D]
  exact .andI (surveyed p A' (scalarAt T x') (scalarAt a.degree x') H' Q' D' hp hn hg)
    (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

theorem two_grid_columns (N x U V R S A H Q D : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le one R)
    (hc : Γ ⊢[PRAAx] comparison (pure U (scalarAt a.degree x)) V (scalarAt T x)
      (scalarAt a.degree x) (scalarAt a.degree x + scalarAt a.degree x) R S)
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation U (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] checkedSurvey A (scalarAt T x) (scalarAt a.degree x) H Q D)
    (ht : Γ ⊢[PRAAx] probesNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a T)))) N x :=
  survey_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    (hf.eqTrans (same_modulus _ _ _ (generator_extends _ _ _ _ _ _ hr hc))) hg ht

#print axioms survey_columns
#print axioms two_grid_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
