import IPRADerivations.Algebra.DividedPowers.EulerInduction

/-! # Euler addition in the ring of finite divided-power tables

Every equality of classes means equality of the reduced tables
provable in the given iPRA context. No factorial, slope, or point
difference needs to be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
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

/-- Two points at speeds r and s and a solution at speed r+s,
all through the origin, satisfy the two cleared addition formulas. -/
theorem euler_addition (a x y z w X Y : PTm n) (r s : Carrier c)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F)
    (hw : Γ ⊢[PRAAx] entry w zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hY : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (ha : slope c a = 0) (p : onCurve c a x y) (q : onCurve c a z w)
    (v : motion c a x y r) (u : motion c a z w s) (t : motion c a X Y (r + s)) :
    let j := ofTable (atLength c (succ c.N))
    den (j x) (j z) ^ 2 * j X = numX (j a) (j x) (j y) (j z) (j w) ∧
    den (j x) (j z) ^ 3 * j Y = numY (j a) (j x) (j y) (j z) (j w) := by
  obtain ⟨ex, ey⟩ := euler_errors_zero c a x y z w X Y r s hx hy hz hw hX hY ha p q v u t
  have ev := of_table_eval (atLength c (succ c.N)) (succ c.N)
  rw [ev _ (le_refl _), value_xError, sub_eq_zero] at ex
  rw [ev _ (le_refl _), value_yError, sub_eq_zero] at ey
  exact ⟨ex, ey⟩

#print axioms euler_addition

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
