import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenteredDigit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Core.EvalTactics

/-! # Exact finite boxes of integral columns

The word for an integral column is formed from its translated entries.
Subtracting the all-H column puts every decoded word back into the box,
including when H is zero. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalColumnBudget (subst_scalar)
open RationalColumnHeight (height height_le cell_le)
open RationalDigitColumns (difference subst_difference difference_integer cell_read digit_le)
open RationalDivision (subtract rationalEq_of_eq)
open RationalIntegralBlocks (integerRect)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d H i X : PTm n}

def count (d H : PTm n) := pw (radix H) d
def center (d H : PTm n) := code (var 1) d (radix H) H
def read (d H k : PTm n) := difference d (radix H) k (center d H)
def digits : PTm 2 := shift (fstT (var 1)) (cell (sndT (var 1)) (var 0) zero)
def index (X d H : PTm n) := code digits d (radix H) (pairT H X)

ipra_subst count [subst_radix]
ipra_subst center [LeanProofs.IPRA.Foundations.FiniteSetExponential.code,subst_ap2,subst_pairT,subst_radix]
ipra_subst read [subst_difference,subst_radix,subst_center]
ipra_subst index [LeanProofs.IPRA.Foundations.FiniteSetExponential.code,subst_ap2,subst_pairT,subst_radix]

theorem digits_at (i H X : PTm n) :
    Γ ⊢[PRAAx] inst2 digits i (pairT H X) ≐ shift H (cell X i zero) := by
  ipra_eval [digits,subst_shift,subst_cell]

theorem read_integer (d H k : PTm n) :
    Γ ⊢[PRAAx] integerRect (read d H k) d one :=
  difference_integer _ _ _ _

theorem index_lt (X d H : PTm n) :
    Γ ⊢[PRAAx] lt (index X d H) (count d H) :=
  code_lt digits (Common.succ_pos (two*H)) d (pairT H X)

theorem center_at (H : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] dg (radix H) i (center d H) ≐ H := by
  have e : Γ ⊢[PRAAx] inst2 (var 1) i H ≐ H := by ipra_eval
  have bound : Γ ⊢[PRAAx] le H (two*H) :=
    le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H Common.one_le_two)
  have small := lt_congr e.eqSymm (.eqRefl _) (Order.lt_succ_of_le bound)
  exact (ev_curry_of_lt (var 1) (Common.succ_pos (two*H)) hi small).eqTrans e

theorem index_at (h : Γ ⊢[PRAAx] le (height X d) H) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] dg (radix H) i (index X d H) ≐ shift H (cell X i zero) := by
  have e := digits_at (Γ := Γ) i H X
  have small := lt_congr e.eqSymm (.eqRefl _) (shift_lt (le_trans (cell_le X hi) h))
  exact (ev_curry_of_lt digits (Common.succ_pos (two*H)) hi small).eqTrans e

theorem read_at (H k : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] cell (read d H k) i zero ≐
      subtract (natCode (dg (radix H) i k)) (natCode H) :=
  RationalDigitGap.cell_read hi (le_refl one)
    (rationalEq_of_eq (cell_read (radix H) k hi (le_refl one)))
    (rationalEq_of_eq ((cell_read (radix H) (center d H) hi (le_refl one)).eqTrans
      (natCode_congr (center_at H hi))))

theorem read_height (d H k : PTm n) :
    Γ ⊢[PRAAx] le (height (read d H k) d) H := by
  refine height_le ?_
  ipra_enter [hi] using [subst_read,subst_cell,subst_scalar]
  ipra_rw [read_at (Syn.shift H) (Syn.shift k) hi] using [subst_scalar]
  exact centered_le (digit_le _ _ _)

#print axioms digits_at
#print axioms read_integer
#print axioms index_lt
#print axioms center_at
#print axioms index_at
#print axioms read_at
#print axioms read_height

end LeanProofs.IPRA.Analysis.RationalColumnSearch
