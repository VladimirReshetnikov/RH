import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernel
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSupport
import IPRADerivations.Combinatorics.SignedBoxColumns

/-! # The two congruence tests on every slot of a signed box

The row length can be chosen independently of the conductor.
A slot contributes zero to the failure count precisely when
both signed column tests pass. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (slotData subst_slotData column)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open Ramanujan (traceKernel traceKernel_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (L N P r s w : PTm n) :=
  pairT (pairT L N) (pairT (pairT P r) (pairT s w))

def passes (L N P r s w j : PTm n) :=
  check traceKernel (column false) (column true) N P r (slotData L N s w j)

def failure : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  monus one (passes (fstT u) (sndT u) (fstT v) (sndT v) (fstT x) (sndT x) (var 0))

def accepts (L N P r s w : PTm n) :=
  eqb (ap2 (sumF failure) L (input L N P r s w)) zero

ipra_subst input
ipra_subst passes [subst_check,subst_slotData]
ipra_subst accepts [subst_eqb,subst_ap2,subst_input]

theorem failure_at (L N P r s w j : PTm n) :
    Γ ⊢[PRAAx] inst2 failure j (input L N P r s w) ≐ monus one (passes L N P r s w j) := by
  ipra_eval [failure,input,subst_passes]

theorem passes_at (L N P r s w j : PTm n)
    (h : Γ ⊢[PRAAx] le one (accepts L N P r s w)) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le one (passes L N P r s w j) :=
  (failure_at L N P r s w j).eqSymm.eqTrans
    (sum_zero_elim failure (Common.eq_of_eqb_compl_zero h) hj)

theorem accepts_of_all (L N P r s w : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶ le one
      (passes (Syn.shift L) (Syn.shift N) (Syn.shift P) (Syn.shift r)
        (Syn.shift s) (Syn.shift w) (var 0)))) :
    Γ ⊢[PRAAx] le one (accepts L N P r s w) := by
  refine Common.eqb_compl_zero_of_eq (sum_zero_of_bounded failure (input L N P r s w) L ?_)
  ipra_enter [_hj] using [subst_input]
  exact (failure_at _ _ _ _ _ _ _).eqTrans h.allImpOpen

theorem symmetric (N P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZB.symmetric traceKernel N P := by
  unfold ZB.symmetric
  ipra_enter [_hi,_hj] with [hp]
  exact traceKernel_symm _ _ _ hp

theorem coefficients (L N P r s w j i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] le one (accepts L N P r s w))
    (hj : Γ ⊢[PRAAx] lt j L) (hi : Γ ⊢[PRAAx] lt i N) :
    let x := slotData L N s w j
    Γ ⊢[PRAAx] ZT.eq ((column false).val i x)
      (ZT.ofNat two * (a (column false) (column true)).val i (data N P r x) +
        (column true).val i x) :=
  recover traceKernel _ _ N P r _ i hp (passes_at L N P r s w j h hj) hi

#print axioms failure_at
#print axioms passes_at
#print axioms accepts_of_all
#print axioms symmetric
#print axioms coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
