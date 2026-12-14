import IPRADerivations.Algebra.DividedPowers.MarkedIdentity
import IPRADerivations.Algebra.DividedPowers.RationalMapExpressions
import IPRADerivations.Algebra.DividedPowers.RationalVelocity
import IPRADerivations.Algebra.DividedPowers.TablePairUniqueness
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # The change of horizontal coordinate in divided powers

For speeds m and mr the two horizontal coordinates satisfy
(1 + tx) X = r²x. The paired recurrence also identifies the
transformed velocity, including at primes dividing the speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients RationalMap
open SeriesExpr (atom)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

def markedDen (t x : PTm n) :=
  tableEval c.q c.F c.R c.S (succ c.N) (1 + atom t * atom x)

theorem marked_den_initial (t x : PTm n) (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (markedDen c t x) zero ≐ coeffUnit c.q c.F c.R c.S := by
  have pos := table_modulus_pos c
  have len := Common.one_le_succ (Γ := Γ) c.N
  have nil := table_eval_initial c.q c.F c.R c.S (succ c.N) (atom t * atom x)
    pos c.hF len (Or.inr hx)
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  refine (jet_add_at _ _ _ _ _ _ len).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (sum_congr _ _ nil ((jet_unit_at_zero _ _ _ _ _ len).eqTrans sq.eqSymm)).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)

variable [ModularCoefficients]

theorem marked_den_value (t x : PTm n) :
    ofTable c (markedDen c t x) = 1 + ofTable c t * ofTable c x :=
  of_table_eval c _ (1 + atom t * atom x) (le_succ_self _)

theorem marked_den_full (t x : PTm n) :
    let j := ofTable (atLength c (succ c.N))
    j (markedDen c t x) = 1 + j t * j x :=
  of_table_eval (atLength c (succ c.N)) _ (1 + atom t * atom x) (le_refl _)

theorem marked_den_slope (t x : PTm n) (ht : slope c t = 0) :
    slope c (markedDen c t x) = ofTable c t * slope c x := by
  rw [markedDen, slope_eval c _ _ (le_refl _)]
  change 0 + (slope c t * ofTable c x + ofTable c t * slope c x) = _
  simp [ht]

theorem marked_coordinate (t r x v X V : PTm n) (a A m : Carrier c)
    (change : Marked.Change a A (ofTable c t) (ofTable c r))
    (ht : slope c t = 0) (hr : slope c r = 0)
    (ix : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (hv : ofTable c v ^ 2 = H a (ofTable c x))
    (sx : slope c x = m * ofTable c v)
    (sv : slope c v = m * K a (ofTable c x))
    (sX : slope c X = m * ofTable c r * ofTable c V)
    (sV : slope c V = m * ofTable c r * K A (ofTable c X)) :
    let j := ofTable (atLength c (succ c.N))
    let D := 1 + j t * j x
    D * j X = j r ^ 2 * j x ∧ D ^ 2 * j V = j r * j v := by
  let M := succ c.N
  let run := tableEval c.q c.F c.R c.S M
  let D := markedDen c t x
  let P := run (atom r * atom r * atom x)
  let E := run (xError P D X)
  let F := run (vError D r v V)
  let j := ofTable c
  let d := 1 + j t * j x
  let dd := j t * m * j v
  have len := le_succ_self (Γ := Γ) c.N
  have full := le_refl (Γ := Γ) M
  have nil {e : SeriesExpr (PTm n)} (h : initialZero Γ c.q c.F e) :=
    table_eval_initial c.q c.F c.R c.S M e (table_modulus_pos c) c.hF (Common.one_le_succ _) h
  have ip : Γ ⊢[PRAAx] entry P zero ≐ coeffZero c.q c.F :=
    nil (e := atom r * atom r * atom x) (Or.inr ix)
  have ie : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F :=
    nil (e := xError P D X) ⟨Or.inr iX,ip⟩
  have if₀ : Γ ⊢[PRAAx] entry F zero ≐ coeffZero c.q c.F :=
    nil (e := vError D r v V) ⟨Or.inr iV,Or.inr iv⟩
  have vp : ofTable c P = ofTable c r ^ 2 * ofTable c x := by
    rw [sq]
    exact of_table_eval c _ (atom r * atom r * atom x) len
  have sp : slope c P = ofTable c r ^ 2 * (m * ofTable c v) := by
    unfold P run
    rw [slope_eval c _ _ full]
    change (slope c r * j r + j r * slope c r) * j x + j r * j r * slope c x = _
    simp [hr,sx,j,sq]
  have sd : slope c D = ofTable c t * m * ofTable c v := by
    rw [marked_den_slope c t x ht, sx, _root_.mul_assoc]
  let g := m*j r*d * (6*(d*j X + j r^2*j x) + A^2*d)
  have errors := table_linear_pair_zero c D E F dd (m*j r) g (2*dd) (marked_den_initial c t x ix)
    ie if₀ (by
      unfold E F run
      rw [slope_eval c _ _ full, tangent_xError, of_table_eval c _ (xError P D X) len, value_xError,
        of_table_eval c _ (vError D r v V) len, value_vError, sd, sX, sp, vp, marked_den_value c t x]
      exact Marked.horizontal_error _ _ _ _ _ _ _)
    (by
      unfold E F run
      rw [slope_eval c _ _ full, tangent_vError, of_table_eval c _ (xError P D X) len, value_xError,
        of_table_eval c _ (vError D r v V) len, value_vError, sd, sV, hr, sv, vp, marked_den_value c t x,
        _root_.add_comm (g * _)]
      simpa [g,dd,d,j] using Marked.velocity_error a A (j x) (j v) (j X) (j V) (j t) (j r) m change hv)
  let b := atLength c M
  obtain ⟨ex,ef⟩ := errors
  unfold E run at ex
  unfold F run at ef
  rw [of_table_eval b _ _ full, value_xError, marked_den_full, sub_eq_zero] at ex
  rw [of_table_eval b _ _ full, value_vError, marked_den_full, sub_eq_zero] at ef
  refine ⟨ex.trans ?_,ef⟩
  rw [sq]
  exact of_table_eval b _ (atom r * atom r * atom x) full

#print axioms marked_den_initial
#print axioms marked_den_value
#print axioms marked_den_full
#print axioms marked_den_slope
#print axioms marked_coordinate

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
