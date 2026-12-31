import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnCauchySchwarz

/-! # Uniform entry bounds for Gaussian Gram matrices

Complex Cauchy–Schwarz bounds the squared modulus of a mixed
entry by the product of two column energies. Each energy is at
most the total. One natural cap works throughout the Jacobi run. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds (column_cauchy_schwarz)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector (adjoint gram)
open GaussianMatrixEnergy (column columnBody column_at total)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub qnegative qnormSq bounded squaredTolerance)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero)
open RationalNonnegativeFiniteSums (entry_le_sum)
open RationalOrderLaws (rationalLE_mul_nonneg rationalLE_of_rationalEq_left)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num)
open RationalScalarRing
open RationalSignedInteger (natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U m k s Q i j J a b x y z : PTm n}

theorem column_le_total (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] rationalLE (column T m i) (total T m k) := by
  have cols : Γ ⊢[PRAAx] nonnegativeRows columnBody k (pairT T m) := by
    unfold nonnegativeRows
    ipra_enter [_hj]
    exact rationalLE_congr (.eqRefl _) (column_at _ _ _).eqSymm (column_nonneg _ _ _)
  exact rationalLE_congr (column_at T m i) (.eqRefl _) (entry_le_sum _ _ _ _ hi cols)

theorem norm_bound_of_positive (hx : Γ ⊢[PRAAx] x ≐ pairT a scalarZero)
    (hy : Γ ⊢[PRAAx] y ≐ pairT b scalarZero)
    (h : Γ ⊢[PRAAx] positive (qsub (qmul x y) (qmul (point z) z))) :
    Γ ⊢[PRAAx] rationalLE (qnormSq z) (multiply a b) := by
  have h' := nonneg (rationalLE_zero_of_nonneg_num h.andE₂)
  have d := exactEq (congrFst (qmul_congr hx hy))
  have zz := sound (product_parts (Γ := Γ) z z).andE₁
  ipra_scalar_norm [qsub,qadd,qnegative,exactEq (fst_pair (Γ := Γ) _ _)] at h'
  rw [d,zz] at h'
  apply deriveLE
  ipra_scalar_norm [qmul,qnormSq,realPair,exactEq (fst_pair (Γ := Γ) _ _),
    exactEq (snd_pair (Γ := Γ) _ _)] at h' ⊢
  convert h' using 1
  ring

theorem mixed_gram_norm (T U m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (cell (rightMap (adjoint T m k) U k m s) i j))
      (multiply (column T m i) (column U m j)) :=
  norm_bound_of_positive (gram_diagonal T m hi) (gram_diagonal U m hj)
    (column_cauchy_schwarz T U m k s i j hi hj)

theorem tolerance_one (J : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode J) (natCode J) ≐ squaredTolerance J one := by
  refine (natCode_multiply J J).eqTrans ?_
  unfold squaredTolerance natCode
  ipra_rw [one_mul one] using [RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]

theorem mixed_gram_bounded (hT : Γ ⊢[PRAAx] rationalLE (total T m k) (natCode J))
    (hU : Γ ⊢[PRAAx] rationalLE (total U m s) (natCode J))
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (cell (rightMap (adjoint T m k) U k m s) i j) J one :=
  rationalLE_congr (.eqRefl _) (tolerance_one J) (transitive (mixed_gram_norm T U m hi hj)
    (rationalLE_mul_nonneg (column_nonneg T m i) (column_nonneg U m j)
      (transitive (column_le_total T m hi) hT) (transitive (column_le_total U m hj) hU)))

theorem gram_bounded (h : Γ ⊢[PRAAx] rationalLE (total T m k) (natCode J))
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (gram T m k) i j) J one :=
  mixed_gram_bounded h h hi hj

theorem representative_total_le (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] rationalLE (total T m k) a) :
    Γ ⊢[PRAAx] rationalLE (total (representative T m k Q) m k) a :=
  rationalLE_of_rationalEq_left (representative_spec T m k hq).andE₁.eqSymm h

theorem representative_gram_bounded (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] rationalLE (total T m k) (natCode J))
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (gram (representative T m k Q) m k) i j) J one :=
  gram_bounded (representative_total_le hq h) hi hj

#print axioms column_le_total
#print axioms norm_bound_of_positive
#print axioms mixed_gram_norm
#print axioms tolerance_one
#print axioms mixed_gram_bounded
#print axioms gram_bounded
#print axioms representative_total_le
#print axioms representative_gram_bounded

end LeanProofs.IPRA.Analysis.GaussianJacobi
