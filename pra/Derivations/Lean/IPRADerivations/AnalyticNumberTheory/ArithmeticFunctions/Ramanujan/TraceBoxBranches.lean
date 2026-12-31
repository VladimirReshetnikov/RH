import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSplit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxDifferent

/-! # Local branches of the cyclotomic trace box

At the lifted root only the different times the evaluated column
must vanish modulo P. At the complementary root the column itself
must vanish. This description works at every positive conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative (dividesProduct subst_dividesProduct)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (rootColumn complementZero subst_complementZero split_support_iff)
open QuadraticRootLift (root subst_root)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def branchesAt (f g : ZB) (P Q r y : PTm n) :=
  dividesProduct (rootColumn f g) P (pairT r y) Q ⋏ complementZero f g (phi P) Q r y

def branches (f g : ZB) (P r y : PTm n) := branchesAt f g P P r y

def branchLattice (f g : ZB) (L P r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    branches f g (Syn.shift P) (Syn.shift r) (pairT (var 0) (Syn.shift x)))

ipra_subst branchesAt [subst_dividesProduct,subst_complementZero,phi,subst_ap2]
ipra_subst branches [subst_branchesAt]
ipra_subst branchLattice [subst_branches]

theorem local_branches_iff (f g : ZB) (T P k y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (localConditions f g T P k y) (branches f g P (root T k) y) := by
  have e := (slot_iff f g T P k y hp).iffSymm.iffTrans
    (split_support_iff traceKernel f g (phi P) T P k y hp hd)
  have a := inDual_iff (rootColumn f g) P (pairT (root T k) y) hp
  exact e.iffTrans (.iffAnd a (.iffRefl _))

theorem branch_lattice_iff (f g : ZB) (L T P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw T k)) :
    Γ ⊢[PRAAx] Fm.iff (differentLattice f g L T P k x) (branchLattice f g L P (root T k) x) := by
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  have pos : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift P) := by
    simpa [Fm.shift,Syn.shift] using hp.shift
  have div : Γ.map Fm.shift ⊢[PRAAx] dvd (Syn.shift P) (pw (Syn.shift T) (Syn.shift k)) := by
    simpa [Fm.shift,Syn.shift,dvd,rem,pw] using hd.shift
  simpa only [Syn.shift,subst_root] using!
    local_branches_iff f g (Syn.shift T) (Syn.shift P) (Syn.shift k) (pairT (var 0) (Syn.shift x)) pos div

theorem branch_lattice_iff_closed (f g : ZB) :
    let L : PTm 5 := var 0
    let T : PTm 5 := var 1
    let P : PTm 5 := var 2
    let k : PTm 5 := var 3
    let x : PTm 5 := var 4
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one P ⋏ dvd P (pw T k) ⟶
        Fm.iff (differentLattice f g L T P k x) (branchLattice f g L P (root T k) x)) :=
  closeUniv 5 (.impI (branch_lattice_iff f g _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms local_branches_iff
#print axioms branch_lattice_iff
#print axioms branch_lattice_iff_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
