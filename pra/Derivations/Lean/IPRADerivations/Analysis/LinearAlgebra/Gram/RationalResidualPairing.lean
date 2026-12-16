import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoprimeDenominators

/-! # Integral pairings with residual columns

An orthogonal test family sees no change in the pairing after subtraction
of the projected component. The computed pairing has normalized entries,
so a denominator-one witness transfers to the computed matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalResidualBlock

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_dvd_one)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (represents)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalCoprimeDenominators (denominator_divides)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matMul_sub_right matSub_congr_matEq matSub_zero_right)
open RationalMetricPairing (pairing)
open RationalNormalForm (wellFormed)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem den_one {x y : PTm n} (wf : Γ ⊢[PRAAx] wellFormed x)
    (eq : Γ ⊢[PRAAx] rationalEq x y) (hy : Γ ⊢[PRAAx] denominatorOf y ≐ one) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  have rep : Γ ⊢[PRAAx] represents x (numeratorOf y) (denominatorOf y) := by
    unfold represents ZT.eq
    let u := numeratorOf x
    let v := numeratorOf y
    let a := denominatorOf x
    let b := denominatorOf y
    change Γ ⊢[PRAAx] (v.pos*a+v.neg*zero)+(u.pos*zero+u.neg*b) ≐
      (u.pos*b+u.neg*zero)+(v.pos*zero+v.neg*a)
    unfold rationalEq RationalArgmin.left at eq
    refine Prf.eqTrans ?_ (eq.eqSymm.eqTrans ?_) <;> ipra_ring
  have dvd := denominator_divides _ _ _ (denominator_positive y) wf rep
  exact eq_one_of_dvd_one (Common.pos_of_one_le (denominator_positive x)) (dvd_congr hy dvd)

theorem integer_at {A m i j : PTm n} (h : Γ ⊢[PRAAx] integerMatrix A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] denominatorOf (GaussianPolynomialDeterminantTerms.cell A i j) ≐ one := by
  have row : Γ ⊢[PRAAx] integerRow A m i := by
    ipra_elim h at i with [hi] using [integerMatrix,RationalDeterminantPrimeIntegral.subst_integerRow]
  ipra_elim row at j with [hj] using [integerRow,subst_cell,subst_denominatorOf]

theorem integer_of_matEq {P A m : PTm n} (wf : Γ ⊢[PRAAx] wellFormedRect P m m)
    (eq : Γ ⊢[PRAAx] matEq P A m m) (int : Γ ⊢[PRAAx] integerMatrix A m) :
    Γ ⊢[PRAAx] integerMatrix P m := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] with [wf,eq,int] using [subst_cell,subst_denominatorOf,subst_wellFormedRect,
    subst_matEq,RationalDeterminantPrimeIntegral.subst_integerMatrix]
  refine den_one (wellFormedRect_at wf hi hj) (matEq_at eq hi hj) ?_
  exact integer_at int hi hj

theorem residual_pairing (H E X Y b p q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b q) H q b b) X q b p)
      (zeroMat q p) q p) :
    Γ ⊢[PRAAx] matEq (pairing H E (residual H X Y b p q) b q) (pairing H E Y b q) q q := by
  let T := matMul (transpose E b q) H q b b
  let C := coefficients H X Y b p q
  have zero := matEq_trans (matEq_symm (matMul_assoc T X C q b p q))
    (matEq_trans (matMul_congr_left C q p q orth) (matMul_zero_left q p q C))
  exact matEq_trans (matMul_sub_right T Y _ q b q)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ q q) zero) (matSub_zero_right _ q q))

theorem residual_integer_pairing (H E X Y A b p q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b q) H q b b) X q b p)
      (zeroMat q p) q p)
    (int : Γ ⊢[PRAAx] integerMatrix A q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A q))
    (eq : Γ ⊢[PRAAx] matEq (pairing H E Y b q) A q q) :
    let P := pairing H E (residual H X Y b p q) b q
    Γ ⊢[PRAAx] integerMatrix P q ⋏ nonzero (determinant P q) := by
  have h := matEq_trans (residual_pairing H E X Y b p q orth) eq
  exact .andI (integer_of_matEq (wellFormedRect_matMul _ _ q b q) h int)
    (nonzero_of_rationalEq nz (determinant_congr_matEq _ _ q h))

#print axioms integer_of_matEq
#print axioms residual_pairing
#print axioms residual_integer_pairing

end LeanProofs.IPRA.Analysis.RationalResidualBlock
