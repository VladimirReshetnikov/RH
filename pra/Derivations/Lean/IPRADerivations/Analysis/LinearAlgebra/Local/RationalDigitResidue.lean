import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCodeRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.Foundations.RadixInsert

/-! # Digit columns as one-column residue tables

The two decoders agree for any input word. Recovering the word from
the rectangular key requires the word to fit in the column. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.Table (cell)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalLatticeBox (readRect subst_readRect readRect_at natural_pair rectKey subst_rectKey readRect_key)
open RationalSignedInteger (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d r i j : PTm n}

private theorem read_cell (r : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (column d c r) i j ≐ cell (readRect c d one r) i j := by
  have idx := (congrAdd (one_mul i) (Order.eq_zero_of_lt_one hj)).eqTrans (add_zero i)
  have bit := RuntimePermutationWords.digit_block r i hc hj
  ipra_rw [idx] at bit using [RuntimePermutationWords.subst_digit]
  exact (cell_read c r hi hj).eqTrans ((natCode_congr bit.eqSymm).eqTrans
    ((natural_pair _).eqTrans (readRect_at c r hi hj).eqSymm))

theorem column_readRect (d r : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] column d c r ≐ readRect c d one r := by
  ipra_table_ext [hi,hj] with [hc] using [subst_column,subst_readRect]
  exact read_cell _ hc hi hj

theorem rectKey_column (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] lt r (pw c d)) :
    Γ ⊢[PRAAx] rectKey (column d c r) d one c ≐ r := by
  ipra_rw [column_readRect d r hc] using [subst_rectKey]
  exact readRect_key hc (lt_congr (.eqRefl r) (congrAp2 powF (.eqRefl d) (pw_one c).eqSymm) hr)

theorem zero_column (d c : PTm n) :
    Γ ⊢[PRAAx] column d c zero ≐ zeroMat d one := by
  ipra_table_ext [hi,hj] using [subst_column,subst_zeroMat]
  exact (cell_read _ zero hi hj).eqTrans ((natCode_congr (RadixInsert.digit_zero _ _)).eqTrans
    (zeroMat_at _ _ _ _ hi hj).eqSymm)

#print axioms column_readRect
#print axioms rectKey_column
#print axioms zero_column

end LeanProofs.IPRA.Analysis.RationalDigitColumns
