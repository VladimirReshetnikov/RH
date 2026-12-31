import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceDifferent
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxDualSupport

/-! # The trace box in terms of the cyclotomic different

A pair in each slot must be killed by the quadratic power modulo P.
Each of its two power-basis polynomials must also be killed by X Φ′
modulo P. This characterizes the universal integral dot tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (dividesProduct subst_dividesProduct trace_criterion)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (powerCondition subst_powerCondition inDual subst_inDual dualSupport)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localConditions (f g : ZB) (T P k y : PTm n) :=
  powerCondition f g (phi P) T P k y ⋏ dividesProduct f P y P ⋏ dividesProduct g P y P

def differentLattice (f g : ZB) (L T P k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    localConditions f g (Syn.shift T) (Syn.shift P) (Syn.shift k) (pairT (var 0) (Syn.shift x)))

ipra_subst localConditions [subst_powerCondition,subst_dividesProduct,phi,subst_ap2]
ipra_subst differentLattice [subst_localConditions]

theorem inDual_iff (f : ZB) (P y : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (inDual traceKernel f (phi P) P y) (dividesProduct f P y P) := by
  let q := pred P
  ipra_rw [Common.pos_of_one_le hp] using [Fm.iff,subst_inDual,subst_dividesProduct,phi,subst_ap2]
  have h := Common.one_le_succ (Γ := Γ) q
  refine Prf.iffTrans ?_ (trace_criterion f q y _ h)
  exact .iffI (.impI (ZB.testDiv_of_allDots _ _ _ _ h.wk Prf.hyp0))
    (.impI (ZB.allDots_of_testDiv _ _ _ _ h.wk Prf.hyp0))

theorem slot_iff (f g : ZB) (T P k y : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (dualSupport traceKernel f g (phi P) T P k y)
      (localConditions f g T P k y) :=
  .iffAnd (.iffRefl _) (.iffAnd (inDual_iff f P y hp) (inDual_iff g P y hp))

theorem different_lattice_iff (f g : ZB) (L T P k x : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (lattice f g L (phi P) T P k x) (differentLattice f g L T P k x) := by
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift P) := by
    simpa [Fm.shift,Syn.shift] using hp.shift
  simpa only [Syn.shift,phi,subst_ap2] using!
    slot_iff f g (Syn.shift T) (Syn.shift P) (Syn.shift k) (pairT (var 0) (Syn.shift x)) pos

theorem different_lattice_iff_closed (f g : ZB) :
    let L : PTm 5 := var 0
    let T : PTm 5 := var 1
    let P : PTm 5 := succ (var 2)
    let k : PTm 5 := var 3
    let x : PTm 5 := var 4
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (Fm.iff (lattice f g L (phi P) T P k x) (differentLattice f g L T P k x)) :=
  closeUniv 5 (different_lattice_iff f g _ _ _ _ _ (Common.one_le_succ _))

#print axioms inDual_iff
#print axioms slot_iff
#print axioms different_lattice_iff
#print axioms different_lattice_iff_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
