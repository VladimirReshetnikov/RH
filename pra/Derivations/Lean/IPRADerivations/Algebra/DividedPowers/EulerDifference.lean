import IPRADerivations.Algebra.DividedPowers.EulerAddition

/-! # Euler subtraction in the divided-power table ring

Reflection keeps z fixed and sends w to −w − az. It preserves the
translated cubic and reverses the speed. Applying the addition law
to this trajectory gives the first coordinate of the difference. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients
open Euler
open SeriesExpr (atom)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem euler_difference_x (a x y z w U W : PTm n) (r s : Carrier c)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero c.q c.F)
    (hw : Γ ⊢[PRAAx] entry w zero ≐ coeffZero c.q c.F)
    (hU : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F)
    (hW : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F)
    (ha : slope c a = 0) (p : onCurve c a x y) (q : onCurve c a z w)
    (v : motion c a x y r) (u : motion c a z w s) (t : motion c a U W (r - s)) :
    let j := ofTable (atLength c (succ c.N))
    den (j x) (j z) ^ 2 * j U = numX (j a) (j x) (j y) (j z) (-j w - j a * j z) := by
  let e := -atom w - atom a * atom z
  let w' := tableEval c.q c.F c.R c.S (succ c.N) e
  have init := table_eval_initial c.q c.F c.R c.S (succ c.N) e (table_modulus_pos c) c.hF
    (Common.one_le_succ _) ⟨hw, Or.inr hz⟩
  have val : ofTable c w' = -ofTable c w - ofTable c a * ofTable c z :=
    (of_table_eval c _ e (le_succ_self _)).trans (sub_eq_add_neg _ _).symm
  have deriv : slope c w' = -slope c w - (slope c a * ofTable c z + ofTable c a * slope c z) :=
    (slope_eval c _ e (le_refl _)).trans (sub_eq_add_neg _ _).symm
  have point : onCurve c a z w' := by
    unfold onCurve at q ⊢
    dsimp only at q ⊢
    rw [val, ← q]
    ring
  have move : motion c a z w' (-s) := by
    unfold motion at u ⊢
    dsimp only at u ⊢
    rw [val, deriv, ha, u.1, u.2]
    constructor <;> ring
  rw [sub_eq_add_neg] at t
  have sum := (euler_addition c a x y z w' U W r (-s) hx hy hz init hU hW ha p point v move t).1
  let j := ofTable (atLength c (succ c.N))
  have full : j w' = -j w - j a * j z :=
    (of_table_eval (atLength c (succ c.N)) _ e (le_refl _)).trans (sub_eq_add_neg _ _).symm
  exact sum.trans (congrArg (numX (j a) (j x) (j y) (j z)) full)

#print axioms euler_difference_x

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
