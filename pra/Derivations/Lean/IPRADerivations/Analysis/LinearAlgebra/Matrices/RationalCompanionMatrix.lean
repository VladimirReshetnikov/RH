import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarDiagonal
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComposition
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals

/-! Rational companion matrix for a monic relation
A^m = ∑_{i<m} c_i A^i. Its columns advance the first m powers,
with a single exceptional column containing the coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.Analysis.RationalCompanionMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta delta_canonical table table_lookup)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalArithmetic (select select_one select_zero)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow)
open RationalGaussianEmbedding (embed embed_congr embed_canonical scalarOne embed_zero embed_one)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarRows (rows row_at)
open RationalColumnComposition (equal compose_at)
open RationalSquareComposition (mul lift)
open RationalIntegralBuffers (integer coefficients transfer get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unit (m : PTm n) := RationalScalarDiagonal.diagonal scalarOne m
def bit (i j : PTm n) := RationalScalarDiagonal.entry scalarOne i j
def value (C m i j : PTm n) := select (eqb (succ j) m) (bit i (succ j)) (entry C i)
def body : PTm 3 := value (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)
def companion (C m : PTm n) := table body m m (pairT C m)

ipra_subst unit
ipra_subst bit
ipra_subst value
ipra_subst companion

theorem unit_lookup (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (unit m) i j ≐ bit i j := by
  simpa only [unit,bit,RationalScalarDiagonal.diagonal,RationalScalarDiagonal.body,inst3,
    RationalScalarDiagonal.subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup RationalScalarDiagonal.body m m scalarOne i j hi hj

theorem lookup (C m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (companion C m) i j ≐ value C m i j := by
  refine (table_lookup body m m (pairT C m) i j hi hj).eqTrans ?_
  ipra_congr (value (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair C m,snd_pair C m,.eqRefl i,.eqRefl j] using [inst3,body,subst_value]

theorem integral_bit (p i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (bit i j) := by
  ipra_by_cases e : i ≐ j with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq e)) (integer _ _ hp)
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne e)) (integer _ _ hp)

theorem integral_unit (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralMatrix p (unit m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime]
  exact transfer _ (unit_lookup _ _ _ hi hj) (integral_bit _ _ _ hp)

private theorem integral_value (p C m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] coefficients p C m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integral p (value C m i j) := by
  ipra_by_cases e : succ j ≐ m with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq e)) (get _ _ _ _ hc hi)
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne e)) (integral_bit _ _ _ hp)

theorem integral_companion (p C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] coefficients p C m) :
    Γ ⊢[PRAAx] integralMatrix p (companion C m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hc] using [Fermat.subst_prime,RationalIntegralBuffers.subst_coefficients]
  exact transfer _ (lookup _ _ _ _ hi hj) (integral_value _ _ _ _ _ hp hc hi)

theorem bit_delta (i j : PTm n) : Γ ⊢[PRAAx] embed (bit i j) ≐ delta i j := by
  ipra_by_cases e : i ≐ j
  · exact (embed_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans
      (embed_one.eqTrans (delta_equal i j e).eqSymm)
  · exact (embed_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans
      (embed_zero.eqTrans (delta_unequal i j e).eqSymm)

theorem unit_column (m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (unit m) m) (diagonal qone m m) m j j := by
  unfold equal
  ipra_enter [hi] with [hj]
  exact (RationalScalarDiagonal.lookup _ _ _ _ hi hj).eqTrans
    ((bit_delta _ _).eqTrans ((qmul_one_right _ (delta_canonical _ _)).eqSymm.eqTrans
      (RationalScalarComposition.entry _ _ _ _ hi hj).eqSymm))

theorem identity (B m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift B m) (lift (unit m) m) m) i j ≐ cell (lift B m) i j := by
  have e := matrix_lookup B m m i j hi hj
  exact (compose_at (lift B m) (unit_column m j hj) hi hj hj).eqTrans
    ((RationalScalarComposition.right (lift B m) qone m i j hi hj).eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.canonical_congr e (embed_canonical _)))))

theorem next_column (C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] equal (lift (companion C m) m) (lift (unit m) m) m j (succ j) := by
  unfold equal
  ipra_enter [hi] with [hj,h]
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans (embed_congr ?_)
    (matrix_lookup _ _ _ _ _ hi h).eqSymm)
  exact (lookup _ _ _ _ hi hj).eqTrans ((select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt h))).eqTrans
    (unit_lookup _ _ _ hi h).eqSymm)

theorem last_column (C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] succ j ≐ m) :
    Γ ⊢[PRAAx] equal (lift (companion C m) m) (lift (rows C m) m) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj,h]
  have hm := le_trans (Common.one_le_succ _) hi
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans (embed_congr ?_)
    (matrix_lookup _ _ _ _ _ hi hm).eqSymm)
  exact (lookup _ _ _ _ hi hj).eqTrans ((select_one _ _ _ (eqb_of_eq h)).eqTrans
    ((entry_congr (row_at _ _ _ hi) (.eqRefl zero)).eqTrans (singleton_lookup _)).eqSymm)

#print axioms integral_companion
#print axioms identity
#print axioms next_column
#print axioms last_column

end LeanProofs.IPRA.Analysis.RationalCompanionMatrix
