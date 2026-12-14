import IPRADerivations.Algebra.DividedPowers.MarkedCoordinate
import IPRADerivations.Algebra.DividedPowers.ThetaPairProducts

/-! # Changing the mark of a normalized theta series

Only the difference of the logarithmic slopes is prescribed.
In particular the formula allows a common speed that clears the
denominators of the two Gaussian correction terms. Squaring the
theta functions avoids adjoining a formal square root. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients RationalMap
open SeriesExpr (atom)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The logarithmic derivatives of the new and old theta functions
are −v and −V, respectively. X is the old horizontal coordinate
at relative speed r. -/
theorem marked_theta_of_coordinate (t m x u X v V f F : PTm n) (a r : Carrier c)
    (ht : slope c t = 0) (hm : slope c m = 0)
    (htan : ofTable c t * a^2 = 4 + 4 * ofTable c t^2)
    (hr : r^4 = ofTable c t^2 - 1)
    (ix : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (iu : Γ ⊢[PRAAx] entry u zero ≐ coeffZero c.q c.F)
    (iv : Γ ⊢[PRAAx] entry v zero ≐ coeffZero c.q c.F)
    (iV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (if₀ : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S)
    (iF : Γ ⊢[PRAAx] entry F zero ≐ coeffUnit c.q c.F c.R c.S)
    (hu : ofTable c u ^ 2 = H a (ofTable c x))
    (sx : slope c x = ofTable c m * ofTable c u)
    (su : slope c u = ofTable c m * K a (ofTable c x))
    (hx : (1 + ofTable c t * ofTable c x) * ofTable c X = r^2 * ofTable c x)
    (sv : slope c V - slope c v = ofTable c m ^ 2 *
      (r^2 * ofTable c X - ofTable c x - ofTable c t))
    (sf : slope c f = -ofTable c v * ofTable c f)
    (sF : slope c F = -ofTable c V * ofTable c F) :
    let j := ofTable (atLength c (succ c.N))
    j F ^ 2 = j f ^ 2 * (1 + j t * j x) := by
  let N := succ c.N
  let run := tableEval c.q c.F c.R c.S N
  let sqr (A : PTm n) := tableMul c.q c.F c.R c.S N A A
  let D := markedDen c t x
  let dD := run (atom t * atom m * atom u)
  let P := run (atom V - atom v)
  let Q := jetScale c.q c.F N two P
  let g := -ofTable c v + -ofTable c v
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have full := le_refl (Γ := Γ) N
  have len := le_succ_self (Γ := Γ) c.N
  have nil {e : SeriesExpr (PTm n)} (h : initialZero Γ c.q c.F e) :=
    table_eval_initial c.q c.F c.R c.S N e (table_modulus_pos c) c.hF pos h
  have idD : Γ ⊢[PRAAx] entry dD zero ≐ coeffZero c.q c.F :=
    nil (e := atom t * atom m * atom u) (Or.inr iu)
  have iP : Γ ⊢[PRAAx] entry P zero ≐ coeffZero c.q c.F :=
    nil (e := atom V - atom v) ⟨iV,iv⟩
  have iQ : Γ ⊢[PRAAx] entry Q zero ≐ coeffZero c.q c.F :=
    (jet_scale_at _ _ _ _ _ _ pos).eqTrans
      ((scalar_right_congr _ _ _ iP).eqTrans (scalar_zero_vec _ _ _))
  have val : ofTable c dD = ofTable c t * ofTable c m * ofTable c u :=
    of_table_eval c N (atom t * atom m * atom u) len
  have sd : slope c D = ofTable c dD := by
    rw [marked_den_slope c t x ht, val, sx, _root_.mul_assoc]
  have sdd : slope c dD = ofTable c t * ofTable c m^2 * K a (ofTable c x) := by
    unfold dD run
    rw [slope_eval c _ _ full]
    change (slope c t * ofTable c m + ofTable c t * slope c m) * ofTable c u +
      ofTable c t * ofTable c m * slope c u = _
    rw [ht,hm,su]
    ring
  have dQ : slope c Q = 2 * (slope c V - slope c v) := by
    unfold Q P run
    rw [slope_scale_two c _ _ full, slope_eval c _ _ full, sub_eq_add_neg]
    rfl
  have log : ofTable c D * slope c dD - ofTable c dD ^ 2 = -ofTable c D ^ 2 * slope c Q := by
    rw [sdd,val,dQ,sv,marked_den_value c t x,Marked.log_second _ _ _ _ _ _ _ htan hr hu hx]
    ring
  have left : slope c (sqr F) = (g - ofTable c Q) * ofTable c (sqr F) := by
    have q : ofTable c Q = 2 * (ofTable c V - ofTable c v) := by
      unfold Q P run
      rw [of_table_scale_two_long c _ _ len, of_table_eval c _ _ len, sub_eq_add_neg]
      rfl
    rw [q, slope_mul_log c sF sF]
    unfold g
    ring
  have e := table_log_derivative c D dD Q (sqr F) (sqr f) g _ _ (marked_den_initial c t x ix)
    idD iQ (table_mul_initial_unit c iF iF) (table_mul_initial_unit c if₀ if₀)
    sd rfl rfl log left (slope_mul_log c sf sf)
  dsimp only
  rw [sq, sq, ← marked_den_full c t x]
  exact e

#print axioms marked_theta_of_coordinate

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
