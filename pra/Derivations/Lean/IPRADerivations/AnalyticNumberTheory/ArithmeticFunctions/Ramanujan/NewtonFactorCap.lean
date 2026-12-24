import IPRADerivations.Algebra.FiniteAlgebra.CyclicProductCap
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafProducts

/-! # A common code bound for the Newton test factors

The factor bound includes the skew element, all projected rows through
the fixed degree, and the square of indices for the test monomials.
Multiplication by any of these factors costs one step of the product cap. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (cap times times_le_succ)
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e m i r A a k : PTm n}

private def leafBody : PTm 2 := leaf (fstT (var 1)) (sndT (var 1)) (var 0)

private def leafRow : PTm 2 :=
  mx leafBody (succ (sndT (var 1))) (pairT (fstT (var 1)) (var 0))

private theorem leaf_body_at (N i r : PTm n) :
    Γ ⊢[PRAAx] inst2 leafBody r (pairT N i) ≐ leaf N i r := by
  ipra_eval [leafBody,subst_leaf]

private theorem leaf_row_at (N e i : PTm n) :
    Γ ⊢[PRAAx] inst2 leafRow i (pairT N e) ≐ mx leafBody (succ e) (pairT N i) := by
  ipra_eval [leafRow,subst_mx,subst_pairT]

def bound (N e : PTm n) :=
  skew N + mx series (succ e) N + mx leafRow (succ e) (pairT N e)
ipra_subst bound [subst_skew,subst_mx,subst_pairT]

theorem skew_le_bound (N e : PTm n) : Γ ⊢[PRAAx] le (skew N) (bound N e) :=
  le_trans (le_add_right (skew N) (mx series (succ e) N)) (le_add_right _ _)

theorem projected_le_bound (N : PTm n) (hm : Γ ⊢[PRAAx] le m e) :
    Γ ⊢[PRAAx] le (projected N m) (bound N e) := by
  have h := le_mx series (x := N) (Order.lt_succ_of_le hm)
  exact le_trans (le_congr (series_at N m) (.eqRefl _) h)
    (le_trans (le_add_left _ (skew N)) (le_add_right _ _))

theorem leaf_le_bound (N : PTm n) (hi : Γ ⊢[PRAAx] le i e) (hr : Γ ⊢[PRAAx] le r e) :
    Γ ⊢[PRAAx] le (leaf N i r) (bound N e) := by
  have inner := le_mx leafBody (x := pairT N i) (Order.lt_succ_of_le hr)
  have outer := le_mx leafRow (x := pairT N e) (Order.lt_succ_of_le hi)
  exact le_trans (le_congr (leaf_body_at N i r) (.eqRefl _) inner)
    (le_trans (le_congr (leaf_row_at N e i) (.eqRefl _) outer) (le_add_left _ _))

theorem times_skew_le_succ (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A k)) :
    Γ ⊢[PRAAx] le (times N a (skew N)) (cap N (bound N e) A (succ k)) :=
  times_le_succ ha (skew_le_bound N e)

theorem times_projected_le_succ (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A k))
    (hm : Γ ⊢[PRAAx] le m e) :
    Γ ⊢[PRAAx] le (times N a (projected N m)) (cap N (bound N e) A (succ k)) :=
  times_le_succ ha (projected_le_bound N hm)

theorem times_leaf_le_succ (ha : Γ ⊢[PRAAx] le a (cap N (bound N e) A k))
    (hi : Γ ⊢[PRAAx] le i e) (hr : Γ ⊢[PRAAx] le r e) :
    Γ ⊢[PRAAx] le (times N a (leaf N i r)) (cap N (bound N e) A (succ k)) :=
  times_le_succ ha (leaf_le_bound N hi hr)

#print axioms skew_le_bound
#print axioms projected_le_bound
#print axioms leaf_le_bound
#print axioms times_skew_le_succ
#print axioms times_projected_le_succ
#print axioms times_leaf_le_succ

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
