import IPRADerivations.Algebra.DividedPowers.SignedRows
import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.ThetaSecondOrder

/-! # Constant, horizontal and logarithmic rows of the signed solution -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable [Coefficients]

theorem pair_image_delta [ModularCoefficients] (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] pairImage q F R S (pairT (eqb i zero) zero) ≐
      inst2 constantBody i (constantData q F (coeffUnit q F R S)) := by
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero,eqb_of_eq (.eqRefl zero)] using [subst_inst2,subst_pairImage,eqb]
    exact pair_image_one _ _ _ _ hq hF hR
  · ipra_rw [s,constant_succ] using [subst_inst2,subst_pairImage,eqb]
    have e : Γ ⊢[PRAAx] eqb (succ (pred i)) zero ≐ zero :=
      eqb_of_ne (.impI (succ_ne_zero .hyp0))
    ipra_rw [e.wk] using [subst_pairImage]
    exact pair_image_zero _ _ _ _ (le_trans Common.one_le_two hq)

variable (c : TableContext Γ)

theorem integer_slope_x (b : ℕ) (C : PTm n) :
    let col := fun f => integerColumn b f c.q c.F c.R c.S c.N C
    slope c (col readX) = ofTable c (col readY) := by
  apply of_table_prefix
  ipra_enter [hi] using [subst_tableDiff,subst_integerColumn]
  ipra_scope i sh Δ shifting [C]
  have rows := readY_through (integer_history_prefix b C' _ _ (le_of_lt hi))
  refine (table_diff_at _ _ _ hi).eqTrans ((integer_column_at b _ _ _ _ _ _ _ _ hi).eqTrans ?_)
  refine (pair_image_congr _ _ _ _ (readX_row (integer_history_step b _ _ _ hi))).eqTrans ?_
  exact pair_matches_at (integer_column_matches b _ _ _ _ _ _ _ _ (le_of_lt hi) rows) (le_refl _)

theorem integer_slope_v (b : ℕ) (C : PTm n) :
    let col := fun f => integerColumn b f c.q c.F c.R c.S c.N C
    slope c (col readV) = ofTable c (col readX) := by
  apply of_table_prefix
  ipra_enter [hi] using [subst_tableDiff,subst_integerColumn]
  ipra_scope i sh Δ shifting [C]
  have rows := readX_through (integer_history_prefix b C' _ _ (le_of_lt hi))
  refine (table_diff_at _ _ _ hi).eqTrans ((integer_column_at b _ _ _ _ _ _ _ _ hi).eqTrans ?_)
  refine (pair_image_congr _ _ _ _ (readV_row (integer_history_step b _ _ _ hi))).eqTrans ?_
  exact pair_matches_at (integer_column_matches b _ _ _ _ _ _ _ _ (le_of_lt hi) rows) (le_refl _)

#print axioms pair_image_delta
#print axioms integer_slope_x
#print axioms integer_slope_v

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
