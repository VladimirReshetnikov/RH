import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitInjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslatedLine
import IPRADerivations.Foundations.FiniteWordRadix

/-! # Copying a centered box into a wider translated box

Writing the digits in the new base preserves every coordinate.
The center of the wider box need only agree entrywise with the old one. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (recode subst_recode recode_digit recode_lt)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDigitColumns (column subst_column cell_read integer)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalSignedInteger (natCode_congr)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d H Z A b : PTm n}

def centerColumn (d H : PTm n) := column d (radix H) (center d H)
def gridPoint (Z d A k : PTm n) := matSub (column d A k) Z d one
def widen (d H A k : PTm n) := recode d (radix H) A k
def narrow (Z d H A j : PTm n) := index (gridPoint Z d A j) d H

ipra_subst centerColumn [subst_column,subst_radix,subst_center]
ipra_subst gridPoint [subst_matSub,subst_column]
ipra_subst widen [subst_recode,subst_radix]
ipra_subst narrow [subst_index,subst_gridPoint]

theorem gridPoint_integer (A k : PTm n) (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] integerRect (gridPoint Z d A k) d one :=
  RationalAffineDeterminant.integer_translate (integer d A k) iz

theorem recode_column (d k : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ba : Γ ⊢[PRAAx] le b A) :
    Γ ⊢[PRAAx] matEq (column d A (recode d b A k)) (column d b k) d one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hb,ba] using [subst_cell,subst_rationalEq,subst_column,subst_recode]
  exact rationalEq_of_eq (ipra_chain [cell_read _ _ hi hj,
    natCode_congr (recode_digit _ hb ba hi), (cell_read _ _ hi hj).eqSymm])

theorem widen_lt (d k : PTm n) (ba : Γ ⊢[PRAAx] le (radix H) A) :
    Γ ⊢[PRAAx] lt (widen d H A k) (pw A d) :=
  recode_lt d (radix H) k (le_trans (Common.one_le_succ (two*H)) ba)

theorem widen_value (k : PTm n) (ba : Γ ⊢[PRAAx] le (radix H) A)
    (ez : Γ ⊢[PRAAx] matEq Z (centerColumn d H) d one) :
    Γ ⊢[PRAAx] matEq (gridPoint Z d A (widen d H A k)) (read d H k) d one :=
  matSub_congr_matEq (recode_column d k (Common.one_le_succ (two*H)) ba) ez

#print axioms subst_centerColumn
#print axioms subst_gridPoint
#print axioms subst_widen
#print axioms subst_narrow
#print axioms gridPoint_integer
#print axioms recode_column
#print axioms widen_lt
#print axioms widen_value

end LeanProofs.IPRA.Analysis.RationalColumnSearch
