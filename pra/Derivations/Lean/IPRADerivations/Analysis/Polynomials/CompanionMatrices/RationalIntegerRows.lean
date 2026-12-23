import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.Polynomials.Representation.RationalAffineRows
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsRemainderInteger

/-! # Integral constants and signed affine combinations of rational rows

The constant table has just one possible nonzero cell, at the last
stored row. The affine operation also gives scalar multiplication when
its first argument is the zero table. Neither operation needs a positive
length or a modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (integerEntries denominator_congr integer_zero integer_natCode integer_negative)
open CyclotomicRowsRemainderInteger (zero_rows_integer)
open GaussianEuclideanDistanceName (fraction)
open RationalArithmetic (negative select_one select_zero)
open RationalMonicConstant (constant subst_constant)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (zeroRows)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open SpreadNeighborOrderEvaluation (integral_affine)
open TerminalVacuumCyclotomicAffineRows (affineRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C G H m : PTm n}

theorem integer_singleton (h : Γ ⊢[PRAAx] denominatorOf (entry C zero) ≐ one) :
    Γ ⊢[PRAAx] integerEntries C one := by
  unfold integerEntries
  ipra_enter [hj] with [h] using [subst_entry,subst_denominatorOf]
  have z := le_antisymm (Order.le_of_lt_succ hj) (zero_le _)
  ipra_rw [z] using [subst_entry,subst_denominatorOf]
  exact h

theorem integer_diagonal_entry (i j : PTm n) (a : Γ ⊢[PRAAx] denominatorOf A ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (RationalScalarDiagonal.entry A i j) ≐ one := by
  ipra_by_cases e : i ≐ j with *
  · exact (denominator_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans a
  · exact (denominator_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans integer_zero

theorem integer_constant (m : PTm n) (a : Γ ⊢[PRAAx] denominatorOf A ≐ one) :
    Γ ⊢[PRAAx] integerRows (constant A m) m zero := by
  unfold integerRows
  ipra_enter [hi] with [a] using [subst_constant,subst_denominatorOf]
  exact integer_singleton ((denominator_congr (RationalMonicConstant.lookup _ _ _ hi)).eqTrans
    (integer_diagonal_entry _ _ a))

/-- Taking a = 0 or a = 1 gives the constant tables of scalarZero and scalarOne. -/
theorem integer_natural (a m : PTm n) :
    Γ ⊢[PRAAx] integerRows (constant (fraction a one) m) m zero :=
  integer_constant m (integer_natCode a)

/-- At a = 1 this is closure under addition. -/
theorem integer_affine_natural (a : PTm n)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] integerRows (affineRows G H (fraction a one) m) m zero :=
  integral_affine _ _ _ _ g h (integer_natCode a)

theorem integer_affine_negative (a : PTm n)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] integerRows (affineRows G H (negative (fraction a one)) m) m zero :=
  integral_affine _ _ _ _ g h (integer_negative _ (integer_natCode a))

theorem integer_scale (h : Γ ⊢[PRAAx] integerRows H m zero) (a : Γ ⊢[PRAAx] denominatorOf A ≐ one) :
    Γ ⊢[PRAAx] integerRows (affineRows (zeroRows m zero) H A m) m zero :=
  integral_affine _ _ _ _ (zero_rows_integer m zero) h a

#print axioms integer_constant
#print axioms integer_natural
#print axioms integer_affine_natural
#print axioms integer_affine_negative
#print axioms integer_scale

end LeanProofs.IPRA.Analysis.RationalMonicAction
