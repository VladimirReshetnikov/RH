import IPRADerivations.Algebra.DividedPowers.RationalMapCertificate
import IPRADerivations.Algebra.DividedPowers.CurveRationalMap
import IPRADerivations.Algebra.DividedPowers.TableChainRule

/-! # A rational map certificate evaluated in the source derivative ring

The three polynomial tables are read through degree m + 1. The
differentiated tables need only m + 1 entries. Neither bound
depends on the number of rows in the curve history. -/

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

variable [ModularCoefficients] (c : TableContext Γ)

def curvePolynomialCertificate (a b z m A B C : PTm n) : Prop :=
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX (succ c.N) H
  let t := ofTable c
  let f i P := t (evalTable c.q c.F c.R c.S i (succ c.N) x P)
  let g P := f m (polyDerivative c.q c.F (succ m) P)
  polynomialIdentities (t (jetConst c.q c.F (succ c.N) a)) (t x) (t (jetConst c.q c.F c.N z))
    (f (succ m) A) (f (succ m) B) (f (succ m) C) (g A) (g B) (g C)

theorem curve_map_of_polynomial (a b z m A B C : PTm n)
    (h : curvePolynomialCertificate c a b z m A B C) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX (succ c.N) H
    let E := evalTable c.q c.F c.R c.S (succ m) (succ c.N) x
    curveMapIdentities c a b z (E A) (E B) (E C) := by
  intro H x E
  exact map_identities_of_polynomial c _ _ _ (E A) (E B) (E C) _ _ _ _ (curve_point c a b)
    (curve_motion c a b) (slope_eval_table c m x A) (slope_eval_table c m x B)
    (slope_eval_table c m x C) h

#print axioms curve_map_of_polynomial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
