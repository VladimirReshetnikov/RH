import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxSupport

/-! # Computing the trace character on two signed words

Sum the products of the reduced digits at each slot. Reducing
that sum modulo two gives the binary exponent. The two words
may come from different radii. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (slotData subst_slotData column)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open Ramanujan (traceKernel traceKernel_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing (readDigit)

def coords (L N P r s w j : PTm n) :=
  data N P r (slotData L N s w j)

def bit (N x y : PTm n) :=
  rem (ZB.digitDot (z traceKernel (column false) (column true))
    (u (column false) (column true)) N x y two) two

def slot (L N P r s w t v j : PTm n) :=
  bit N (coords L N P r s w j) (coords L N P r t v j)

def query (L N P r s w t v : PTm n) :=
  pairT (pairT (pairT L N) (pairT P r)) (pairT (pairT s w) (pairT t v))

def term : PTm 2 :=
  let x := fstT (fstT (var 1))
  let y := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  slot (fstT x) (sndT x) (fstT y) (sndT y) (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def pairing (L N P r s w t v : PTm n) :=
  rem (ap2 (sumF term) L (query L N P r s w t v)) two

ipra_subst coords [subst_data,subst_slotData]
ipra_subst bit [ZB.subst_digitDot,rem,subst_ap2,two]
ipra_subst slot [subst_bit,subst_coords]
ipra_subst query
ipra_subst pairing [rem,subst_ap2,subst_query,two]

theorem term_at (L N P r s w t v j : PTm n) :
    Γ ⊢[PRAAx] inst2 term j (query L N P r s w t v) ≐ slot L N P r s w t v j := by
  ipra_eval [term,query,subst_slot]

theorem trace_at (L N P T k s w t v j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (even : Γ ⊢[PRAAx] dvd two T)
    (hx : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w))
    (hy : Γ ⊢[PRAAx] le one (accepts L N P (root T k) t v)) (hj : Γ ⊢[PRAAx] lt j L) :
    let r := root T k
    Γ ⊢[PRAAx] inst2 term j (query L N P r s w t v) ≐
      readDigit traceKernel (a (column false) (column true)) (lift (column true))
        N P P T two (coords L N P r s w j) (coords L N P r t v j) :=
  (term_at _ _ _ _ _ _ _ _ _).eqTrans
    (digit_at traceKernel (column false) (column true) N P T k two _ _ hp Common.one_le_two h even
      (symmetric N P hp) (passes_at L N P _ s w j hx hj) (passes_at L N P _ t v j hy hj)).eqSymm

#print axioms term_at
#print axioms trace_at

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
