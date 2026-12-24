import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Differences of matrices with natural entries

Digits in the interval [0, R] give differences of absolute value at most R.
A zero difference forces equality of the two original digits,
even when the matrices store noncanonical rational codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDigitGap

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open RationalArgmin (rationalEq)
open RationalArithmetic (represents)
open RationalDivision (subtract subtract_rationalEq_congr rationalEq_of_eq rationalEq_trans
  add_subtract_cancel_left add_rationalEq_congr rationalEq_refl add_zero_right)
open RationalGaussianEmbedding (embed scalarZero bounded_fraction_iff rational_equal_of_scalar_recode)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalMatrixTraceAndProjectors (matSub matSub_at)
open RationalOrderLaws (natCode_inj)
open RationalRepresentations (represents_negative scalar_add_same scalar_congr)
open RationalSignedInteger (natCode natCode_represents)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y m k i j x y R : PTm n}

theorem integer_of_natCode {c : PTm n} (h : Γ ⊢[PRAAx] c ≐ natCode x) :
    Γ ⊢[PRAAx] denominatorOf c ≐ one :=
  (congrSucc (congrSnd h)).eqTrans (normalize_unit_denominator (ZT.ofNat x))

theorem cell_read (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hx : Γ ⊢[PRAAx] rationalEq (cell X i j) (natCode x))
    (hy : Γ ⊢[PRAAx] rationalEq (cell Y i j) (natCode y)) :
    Γ ⊢[PRAAx] cell (matSub X Y m k) i j ≐ subtract (natCode x) (natCode y) :=
  (matSub_at X Y m k i j hi hj).eqTrans (subtract_rationalEq_congr hx hy)

theorem cell_bound (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hx : Γ ⊢[PRAAx] rationalEq (cell X i j) (natCode x))
    (hy : Γ ⊢[PRAAx] rationalEq (cell Y i j) (natCode y))
    (bx : Γ ⊢[PRAAx] le x R) (by' : Γ ⊢[PRAAx] le y R) :
    Γ ⊢[PRAAx] bounded (embed (cell (matSub X Y m k) i j)) R one := by
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat x + -ZT.ofNat y) ⟨x, y⟩ :=
    congrAdd (add_zero x) (zero_add y).eqSymm
  have h : Γ ⊢[PRAAx] represents (cell (matSub X Y m k) i j) ⟨x, y⟩ one :=
    scalar_congr (cell_read hi hj hx hy).eqSymm e (.eqRefl one)
      (scalar_add_same _ _ _ _ one (le_refl one) (natCode_represents x)
        (represents_negative _ _ _ (natCode_represents y)))
  exact (bounded_fraction_iff R (le_refl one) (le_refl one) h).iffMpr
    (mul_le_mul_right one (absd_le (le_trans bx (le_add_left R y)) (le_trans by' (le_add_left R x))))

theorem eq_of_zero (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (hx : Γ ⊢[PRAAx] rationalEq (cell X i j) (natCode x))
    (hy : Γ ⊢[PRAAx] rationalEq (cell Y i j) (natCode y))
    (hz : Γ ⊢[PRAAx] rationalEq (cell (matSub X Y m k) i j) scalarZero) :
    Γ ⊢[PRAAx] x ≐ y := by
  have h := rationalEq_trans (rationalEq_of_eq (cell_read hi hj hx hy).eqSymm) hz
  apply natCode_inj
  exact rational_equal_of_scalar_recode _ _
    ((add_subtract_cancel_left (natCode y) (natCode x)).eqSymm.eqTrans
      ((add_rationalEq_congr (rationalEq_refl (natCode y)) h).eqTrans (add_zero_right (natCode y))))

#print axioms cell_bound
#print axioms eq_of_zero

end LeanProofs.IPRA.Analysis.RationalDigitGap
