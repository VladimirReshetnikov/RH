import IPRADerivations.Algebra.DividedPowers.CurveAddition

/-! # The two cleared addition identities as one iPRA derivation

All orders and speeds are object-language terms. The only
hypotheses concern the coefficient parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler

variable [ModularCoefficients]

theorem curve_addition_derivation (q F R S a b r s N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let H := curveHistory q F R S a b N
    let M := succ N
    let X := sequence readX M H
    let Y := sequence readY M H
    let D := jetRescale q F R S M
    let A := jetConst q F M a
    let t := coeffAdd q F r s
    let run := tableEval q F R S M
    let red := jetAct q F R S M (coeffUnit q F R S)
    let Z := jetZero q F M
    Γ ⊢[PRAAx]
      (red (run (xError A (D r X) (D r Y) (D s X) (D s Y) (D t X))) ≐ Z) ⋏
      (red (run (yError A (D r X) (D r Y) (D s X) (D s Y) (D t Y))) ≐ Z) := by
  intro H M X Y D A t run red Z
  let c : TableContext Γ := ⟨q, F, R, S, N, hq, hF, hR⟩
  let d := atLength c M
  have zero_of_value (e : SeriesExpr (PTm n)) (he : e.value (ofTable d) = 0) :
      Γ ⊢[PRAAx] red (run e) ≐ Z :=
    (of_table_zero_iff d _).1 ((of_table_eval d M e (le_refl _)).trans he)
  have h := curve_addition c a b r s
  refine .andI (zero_of_value (xError A (D r X) (D r Y) (D s X) (D s Y) (D t X)) ?_)
    (zero_of_value (yError A (D r X) (D r Y) (D s X) (D s Y) (D t Y)) ?_)
  · rw [value_xError, sub_eq_zero]
    exact h.1
  · rw [value_yError, sub_eq_zero]
    exact h.2

#print axioms curve_addition_derivation

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
