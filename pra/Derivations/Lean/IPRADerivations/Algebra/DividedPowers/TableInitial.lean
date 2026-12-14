import IPRADerivations.Algebra.DividedPowers.TableExpression
import IPRADerivations.Algebra.FiniteSeries.BinomialInitial

/-! # A sufficient test for the constant term to vanish

A product needs only one vanishing factor. This test on a fixed
expression can certify the initial values of a recurrence without
evaluating its nonzero constants. -/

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

def initialZero (Γ : List (Fm PTm n)) (q F : PTm n) : SeriesExpr (PTm n) → Prop
  | .atom X => Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F
  | .unit => False
  | .sum a b => initialZero Γ q F a ∧ initialZero Γ q F b
  | .neg a => initialZero Γ q F a
  | .prod a b => initialZero Γ q F a ∨ initialZero Γ q F b

private theorem table_mul_initial (q F R S M X Y : PTm n) (h : Γ ⊢[PRAAx] le one M)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (tableMul q F R S M X Y) zero ≐ coeffZero q F :=
  (table_mul_at _ _ _ _ _ _ _ _ h).eqTrans
    (binomial_zero_right _ _ _ _ _ _ _ _ ((jet_entry _ _).eqTrans hy))

theorem table_eval_initial (q F R S M : PTm n) (e : SeriesExpr (PTm n))
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] le one M) (init : initialZero Γ q F e) :
    Γ ⊢[PRAAx] entry (tableEval q F R S M e) zero ≐ coeffZero q F := by
  induction e with
  | atom => exact init
  | unit => exact False.elim init
  | sum _ _ ih ik =>
    rw [initialZero] at init
    refine (jet_add_at _ _ _ _ _ _ h).eqTrans ?_
    exact (sum_congr _ _ (ih init.1) (ik init.2)).eqTrans (empty_add_empty _ _)
  | neg _ ih =>
    refine (jet_scale_at _ _ _ _ _ _ h).eqTrans ?_
    exact (scalar_right_congr _ _ _ (ih init)).eqTrans (scalar_zero_vec _ _ _)
  | prod _ _ ih ik =>
    rw [initialZero] at init
    cases init with
    | inl hx =>
      refine (entry_congr (table_mul_comm _ _ _ _ _ _ _ hq hF) (.eqRefl _)).eqTrans ?_
      exact table_mul_initial _ _ _ _ _ _ _ h (ih hx)
    | inr hy => exact table_mul_initial _ _ _ _ _ _ _ h (ik hy)

#print axioms table_eval_initial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
