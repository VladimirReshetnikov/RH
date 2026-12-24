import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssembleRows

/-! # Pairing algebra coordinates by a linear functional

Row i applies the functional τ after multiplication by the i-th basis element. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (subMat)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_congr cell_congr)
open RationalRowLookup (assembleRows subst_assembleRows assembleRows_at assembleRows_row)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i j : PTm n}

private def rowBody : PTm 2 :=
  let d := sndT (sndT (var 1))
  matMul (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)) one d d

def form (E d τ : PTm n) := assembleRows rowBody d d (pairT τ (pairT E d))

ipra_subst form [subst_assembleRows]

private theorem rowBody_at (E d τ i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (pairT τ (pairT E d)) ≐ matMul τ (entry E i) one d d := by
  ipra_eval [rowBody,subst_matMul,subst_entry]

theorem form_cell (E τ : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (form E d τ) i j ≐ cell (matMul τ (entry E i) one d d) zero j :=
  (assembleRows_at rowBody (pairT τ (pairT E d)) hi hj).eqTrans
    (cell_congr (rowBody_at E d τ i) (.eqRefl _) (.eqRefl _))

theorem form_at (E τ : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (form E d τ) i j) (cell (matMul τ (entry E i) one d d) zero j) :=
  rationalEq_of_eq (form_cell E τ hi hj)

theorem form_row (E τ : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (subMat (form E d τ) i zero one d) (matMul τ (entry E i) one d d) one d :=
  matEq_congr (.eqRefl _) (rowBody_at E d τ i) (.eqRefl _) (.eqRefl _)
    (assembleRows_row rowBody d (pairT τ (pairT E d)) hi)

#print axioms subst_form
#print axioms rowBody_at
#print axioms form_cell
#print axioms form_at
#print axioms form_row

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
