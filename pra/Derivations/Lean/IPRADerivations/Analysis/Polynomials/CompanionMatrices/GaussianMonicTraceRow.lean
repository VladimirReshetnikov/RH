import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceColumns

/-! # A single row for a block of consecutive traces

In the quotient by F form the product of the reduced X^s G
with the reduced Euler derivative X F′. The top coefficient
of this product after another i shifts reads the trace of
multiplication by X^(s+i+1)G for every i below the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows (differentRows)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixTrace (trace)
open RationalMonicAction (action)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicCommutation (commute)
open RationalSquareComposition (get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockProduct (F G m s : PTm n) := derivativeProduct F (orbitRows F G m s) m
def blockMatrix (F G m s : PTm n) := action F (blockProduct F G m s) m

ipra_subst blockProduct
ipra_subst blockMatrix

theorem leading_in_row (F G m s i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] leading (blockProduct F G m (s+i)) m ≐
      cell (blockMatrix F G m s) (slot m zero) i := by
  let D := differentRows F m
  let U := orbitRows F G m (s+i)
  let V := orbitRows F G m s
  have hr := slot_range m zero hm
  have left := get (commute (Γ := Γ) F U D m) hr hm
  have right := get (commute (Γ := Γ) F V D m) hr hi
  have p := get (RationalMonicAction.product F V D m hm len hF) hr hi
  have e := product_column (action F D m) F G m s _ i hF hG hr hi
  exact (dot_eq_leading F U m hm len hF).eqSymm.eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hr hm).eqSymm.eqTrans
      ((left.eqTrans e).eqTrans (p.eqTrans right).eqSymm))

theorem trace_in_row (F G m s i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] trace (embeddedMatrix F (orbitRows F G m (succ (s+i))) m) m ≐
      cell (blockMatrix F G m s) (slot m zero) i :=
  (orbit_trace F G m _ hm len hF hG).eqTrans (leading_in_row F G m s i hm len hF hG hi)

#print axioms leading_in_row
#print axioms trace_in_row

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
