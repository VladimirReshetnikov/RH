import IPRADerivations.Algebra.DividedPowers.TableInduction
import IPRADerivations.Algebra.DividedPowers.TableLocalMap
import IPRADerivations.Algebra.DividedPowers.CurveMotionMap

/-! # Both cleared Euler errors vanish by one bounded induction

Transport the velocity equations and the two cubic equations
to the step. Only the two error tables need to occur in the
quantifier-free induction predicate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler

private theorem shift_x_error (q F R S N a x y z w T : PTm n) :
    Syn.shift (tableEval q F R S (succ N) (xError a x y z w T)) =
      tableEval (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (succ (Syn.shift N))
        (xError (Syn.shift a) (Syn.shift x) (Syn.shift y) (Syn.shift z) (Syn.shift w) (Syn.shift T)) := by
  rw [Syn.shift, subst_tableEval, PTm.subst_succ]
  rfl

private theorem shift_y_error (q F R S N a x y z w T : PTm n) :
    Syn.shift (tableEval q F R S (succ N) (yError a x y z w T)) =
      tableEval (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (succ (Syn.shift N))
        (yError (Syn.shift a) (Syn.shift x) (Syn.shift y) (Syn.shift z) (Syn.shift w) (Syn.shift T)) := by
  rw [Syn.shift, subst_tableEval, PTm.subst_succ]
  rfl

variable [ModularCoefficients] (c : TableContext Γ)

theorem euler_errors_zero (a x y z w X Y : PTm n) (r s : Carrier c)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F)
    (hw : Γ ⊢[PRAAx] entry w zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hY : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (ha : slope c a = 0) (p : onCurve c a x y) (q : onCurve c a z w)
    (v : motion c a x y r) (u : motion c a z w s) (t : motion c a X Y (r + s)) :
    let next := ofTable (atLength c (succ c.N))
    let run := tableEval c.q c.F c.R c.S (succ c.N)
    next (run (xError a x y z w X)) = 0 ∧ next (run (yError a x y z w Y)) = 0 := by
  apply table_pair_induct c
  intro φ ψ i
  dsimp only
  intro hi ex ey
  rw [shift_x_error] at ex ⊢
  rw [shift_y_error] at ey ⊢
  let b := atLength (shifted c φ ψ) i
  let f := stepMap c φ ψ i hi
  have vals := step_map_table c φ ψ i hi
  have derivs := step_map_slope c φ ψ i hi
  have sum := motion_map f Syn.shift vals derivs t
  rw [map_add] at sum
  have init {A : PTm n} (h : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F) :
      φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx] entry (Syn.shift A) zero ≐ coeffZero b.q b.F := by
    have h' := Order.shift_eq h
    simp only [Syn.shift, subst_entry, subst_coeffZero, PTm.subst_zero] at h'
    exact h'.wk2
  exact euler_table_step b (succ (shifted c φ ψ).N) (Syn.shift a) (Syn.shift x)
    (Syn.shift y) (Syn.shift z) (Syn.shift w) (Syn.shift X) (Syn.shift Y) (f r) (f s)
    (Common.succ_le_succ hi) (init hx) (init hy) (init hz) (init hw) (init hX) (init hY)
    (zero_slope_map f Syn.shift derivs ha)
    (on_curve_map f Syn.shift vals p) (on_curve_map f Syn.shift vals q)
    (motion_map f Syn.shift vals derivs v) (motion_map f Syn.shift vals derivs u) sum ex ey

#print axioms euler_errors_zero

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
