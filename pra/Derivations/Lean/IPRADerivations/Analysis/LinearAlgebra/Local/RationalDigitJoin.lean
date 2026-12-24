import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Foundations.WordZip

/-! # Splitting a column of paired digits

Each digit in radix L c is c times its upper digit plus its residue.
The input words can have arbitrary digits beyond the d retained rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.Table (cell)
open RationalAlgebra (add_congr multiply_congr)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalSignedInteger (natCode subst_natCode natCode_add natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L c d i j : PTm n}

private theorem join_cell (w r : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hc : Γ ⊢[PRAAx] le one c) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (column d (L*c) (WordZip.join L c d w r)) i j ≐
      cell (matAdd (scaleMat (natCode c) (column d L w) d one) (column d c r) d one) i j := by
  have row := ((scaleMat_at (natCode c) (column d L w) d one i j hi hj).eqTrans
    (multiply_congr (.eqRefl _) (cell_read L w hi hj))).eqTrans (natCode_multiply _ _)
  have rhs := ((matAdd_at (scaleMat (natCode c) (column d L w) d one) (column d c r)
    d one i j hi hj).eqTrans (add_congr row (cell_read c r hi hj))).eqTrans (natCode_add _ _)
  exact (cell_read (L*c) (WordZip.join L c d w r) hi hj).eqTrans
    ((natCode_congr ((WordZip.join_digit w r hL hc hi).eqTrans
      (congrAdd (mul_comm _ _) (.eqRefl _)))).eqTrans rhs.eqSymm)

theorem joined (d w r : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] column d (L*c) (WordZip.join L c d w r) ≐
      matAdd (scaleMat (natCode c) (column d L w) d one) (column d c r) d one := by
  ipra_table_ext [hi,hj] with [hL,hc] using
    [subst_column,WordZip.subst_join,subst_matAdd,subst_scaleMat,subst_natCode]
  exact join_cell _ _ hL hc hi hj

#print axioms joined

end LeanProofs.IPRA.Analysis.RationalDigitColumns
