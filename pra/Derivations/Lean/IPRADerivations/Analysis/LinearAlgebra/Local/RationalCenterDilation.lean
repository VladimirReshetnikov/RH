import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWidenedBox
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling

/-! # Scaling the center of a digit box

The box of radius qH fits inside the enlarged radix q(2H+1).
Its center column is the q-fold multiple of the original center. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalAlgebra (multiply_congr)
open RationalDigitColumns (cell_read)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i j q : PTm n}

theorem radix_dilation (H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (radix (q*H)) (radix H*q) := by
  unfold radix
  exact le_congr (succ_eq_add_one _).eqSymm (by ipra_ring) (add_le_add_left (two*(q*H)) hq)

private theorem center_entry (H : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (centerColumn d H) i j ≐ natCode H :=
  (cell_read (radix H) (center d H) hi hj).eqTrans (natCode_congr (center_at H hi))

private theorem scaled_entry (q H : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (scaleMat (natCode q) (centerColumn d H) d one) i j ≐
      cell (centerColumn d (q*H)) i j :=
  ipra_chain [scaleMat_at (natCode q) (centerColumn d H) d one i j hi hj,
    multiply_congr (.eqRefl (natCode q)) (center_entry H hi hj), natCode_multiply q H,
    ← center_entry (q*H) hi hj]

theorem center_dilation (d H q : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode q) (centerColumn d H) d one)
      (centerColumn d (q*H)) d one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_scaleMat,subst_natCode,subst_centerColumn,subst_cell,subst_rationalEq]
  exact rationalEq_of_eq (scaled_entry _ _ hi hj)

#print axioms radix_dilation
#print axioms center_dilation

end LeanProofs.IPRA.Analysis.RationalColumnSearch
