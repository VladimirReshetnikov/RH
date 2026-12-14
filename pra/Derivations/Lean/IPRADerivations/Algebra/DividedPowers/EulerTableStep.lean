import IPRADerivations.Algebra.DividedPowers.EulerStep
import IPRADerivations.Algebra.DividedPowers.EulerInitial
import IPRADerivations.Algebra.DividedPowers.TableCancellation

/-! # One more coefficient of both Euler identities in divided powers

Use the two vanishing errors at the current precision as ring
equations. Differentiating the errors and using the equations of
motion kills the next row of each error. The common denominator
has constant term one. -/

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

variable [ModularCoefficients] (c : TableContext Γ)

/-- Membership in the translated cubic in the ring at the chosen precision. -/
def onCurve (a x y : PTm n) : Prop :=
  let v := ofTable c
  v y ^ 2 + v a * v x * v y = v x + v x ^ 3

/-- Differential equations of a point with specified speed. -/
def motion (a x y : PTm n) (r : Carrier c) : Prop :=
  let v := ofTable c
  slope c x = r * (2 * v y + v a * v x) ∧ slope c y = r * (1 + 3 * v x ^ 2 - v a * v y)

theorem euler_table_step (M a x y z w X Y : PTm n) (r s : Carrier c)
    (hM : Γ ⊢[PRAAx] le (succ c.N) M)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F)
    (hw : Γ ⊢[PRAAx] entry w zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hY : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (ha : slope c a = 0) (p : onCurve c a x y) (q : onCurve c a z w)
    (v : motion c a x y r) (u : motion c a z w s) (t : motion c a X Y (r + s))
    (ex : ofTable c (tableEval c.q c.F c.R c.S M (xError a x y z w X)) = 0)
    (ey : ofTable c (tableEval c.q c.F c.R c.S M (yError a x y z w Y)) = 0) :
    let next := ofTable {c with N := succ c.N}
    let run := tableEval c.q c.F c.R c.S M
    next (run (xError a x y z w X)) = 0 ∧ next (run (yError a x y z w Y)) = 0 := by
  have pos := table_modulus_pos c
  have big := le_trans (Common.one_le_succ _) hM
  have ix := x_error_initial _ _ c.R c.S M a x y z w X pos c.hF big hx hy hz hX
  have iy := y_error_initial _ _ c.R c.S M a x y z w Y pos c.hF big hx hy hw hY
  have step := error_tangents (ofTable c) (slope c) a x y z w X Y r s ha p q
    v.1 v.2 u.1 u.2 t.1 t.2
    ((of_table_eval c M _ (le_of_lt hM)).symm.trans ex)
    ((of_table_eval c M _ (le_of_lt hM)).symm.trans ey)
  refine ⟨table_zero_step c x z _ hx ix ex ?_, table_zero_step c x z _ hx iy ey ?_⟩
  · rw [slope_eval c M _ hM]
    exact step.1
  · rw [slope_eval c M _ hM]
    exact step.2

#print axioms euler_table_step

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
