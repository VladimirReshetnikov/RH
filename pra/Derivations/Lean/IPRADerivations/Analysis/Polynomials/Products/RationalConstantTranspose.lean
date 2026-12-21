import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot

/-! # Constant polynomial columns from the rows of a rational matrix

Store the transpose of a rectangular matrix as constant polynomials.
A dot product with a column of another polynomial table then applies
one row of the matrix. Scaling the original rational matrix controls
the local weights of the constant columns and of the resulting product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalConstantTranspose

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table)
open GaussianRationalMatrixFiniteSums (scalarDot)
open RationalArithmetic (multiply)
open RationalConstantMatrix (buffer buffer_evaluation)
open RationalGaussianEmbedding (embed)
open RationalIntegralColumns (weightedTail weightedRow)
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (integralRect subst_integralRect integralRect_at integral_congr)
open RationalPolynomialDot (value dot evaluation subst_value)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalWeightedDot (column tail_column weighted_dot)
open RationalWeightedLocal (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev constant (a d : PTm n) := buffer a d

def body : PTm 3 := constant (cell (fstT (var 2)) (var 1) (var 0)) (sndT (var 2))

def filling (F d b N : PTm n) := table body N b (pairT F d)
def linear (F A d b N r j : PTm n) := dot (filling F d b N) A d r j N

ipra_subst constant
ipra_subst filling
ipra_subst linear

theorem at_constant (a d z : PTm n) :
    Γ ⊢[PRAAx] value (constant a d) d z ≐ embed a :=
  buffer_evaluation a d z

theorem filling_at (F d b N r i : PTm n) (hr : Γ ⊢[PRAAx] lt r b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (filling F d b N) i r ≐ constant (cell F r i) d := by ipra_table hi hr [body]

theorem at_filling (F d b N z r i : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (matrix F b N) r i ≐ value (cell (filling F d b N) i r) d z :=
  (matrix_lookup F b N r i hr hi).eqTrans
    ((RationalPolynomialDot.congr (filling_at F d b N r i hr hi)).eqTrans (at_constant _ _ _)).eqSymm

theorem linear_evaluation (F A d b N r j z Y : PTm n) (hr : Γ ⊢[PRAAx] lt r b)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      cell (Syn.shift Y) (var 0) (Syn.shift j) ≐
        value (cell (Syn.shift A) (var 0) (Syn.shift j)) (Syn.shift d) (Syn.shift z))) :
    Γ ⊢[PRAAx] value (linear F A d b N r j) (d+d) z ≐ scalarDot (matrix F b N) Y N r j := by
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hr] using [subst_matrix,subst_filling,subst_value,subst_cell]
  exact .andI (at_filling _ _ _ _ _ _ _ hr hi) (rows.allOpen.wk.impE hi)

variable {p w F b N : PTm n}

theorem weighted_filling (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat w F b N) b N) :
    Γ ⊢[PRAAx] weightedTail p w (filling F d b N) N zero b d := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hr,_lo] with [hp,hf] using [subst_prime,subst_integralRect,subst_scaleMat,
    subst_coefficients,subst_cell,subst_filling]
  ipra_rw [filling_at _ _ _ _ _ _ hr hi] using [subst_coefficients]
  exact RationalWeightedLocal.constant _ hp
    (integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hr hi) (integralRect_at hf hr hi))

theorem weighted_linear {A d r j a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat w F b N) b N)
    (hr : Γ ⊢[PRAAx] lt r b) (col : Γ ⊢[PRAAx] column p a A N d j) :
    Γ ⊢[PRAAx] coefficients p (multiply w a) (linear F A d b N r j) (succ (d+d)) :=
  weighted_dot hp (tail_column (weighted_filling d hp hf) hr (zero_le _)) col

#print axioms at_filling
#print axioms linear_evaluation
#print axioms weighted_filling
#print axioms weighted_linear

end LeanProofs.IPRA.Analysis.RationalConstantTranspose
