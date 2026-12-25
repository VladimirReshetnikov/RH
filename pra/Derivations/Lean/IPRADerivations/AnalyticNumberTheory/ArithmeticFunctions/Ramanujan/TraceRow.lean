import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceCoordinate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # The scaled half-trace row in the power basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (integerCode)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c h j : PTm n}

private def traceCell : PTm 3 :=
  coordinate (fstT (var 2)) (sndT (var 2)) (var 1)

def traceRow (P c h : PTm n) := table traceCell one h (pairT P c)

ipra_subst traceRow [subst_table]

theorem traceRow_at (P c : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (traceRow P c h) zero j ≐ coordinate P c j := by
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  ipra_table hi hj [traceCell,subst_coordinate]

theorem traceRow_clear (P : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] multiply (natCode (two*c)) (cell (traceRow P c h) zero j) ≐
      integerCode (signed P j) :=
  (RationalAlgebra.multiply_congr (.eqRefl (natCode (two*c))) (traceRow_at P c hj)).eqTrans
    (clear_coordinate P j hc)

#print axioms subst_traceRow
#print axioms traceRow_at
#print axioms traceRow_clear

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
