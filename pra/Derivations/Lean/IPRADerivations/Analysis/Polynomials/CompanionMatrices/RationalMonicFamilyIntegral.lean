import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyPlaces
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLattice
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralTransfer

/-! # Integrality of products of norms from a single polynomial remainder

Multiplication by the reduced comparison has to preserve a full
local lattice. The factors may have poles there.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_multiply_congr rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalIntegralCompanion (rows)
open RationalMonicLattice (lattice lattice_of_rows integral_norm)
open RationalMonicScalarNorm (norm)
open RationalMonicSplitProduct (product_remainder_shape)
open RationalPrimeIntegralTransfer (integral_of_equal)
open RationalPrimeValuation (nonzero congr_value)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A B m N x p e : PTm n} {f : PTm 2}

theorem comparison_in_lattice (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (reduced : Γ ⊢[PRAAx] lattice p F (comparison f F A m N x e) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m N x e) m)) :
    let R := multiply B (power (product (norms f) N (arg F m x)) e)
    Γ ⊢[PRAAx] nonzero R ⋏ integral p R := by
  have eq := rationalEq_symm (rationalEq_trans (norm_comparison e hm len hf ha hs)
    (rationalEq_multiply_congr base (rationalEq_of_eq (.eqRefl _))))
  have h := integral_norm hp reduced
  exact .andI (congr_value _ _ _ hp hn eq).andE₁
    (integral_of_equal _ _ _ hp (multiply_guard _ _) eq h)

theorem integral_comparison (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (base : Γ ⊢[PRAAx] rationalEq (norm F A m) B)
    (modulus : Γ ⊢[PRAAx] rows p F m)
    (reduced : Γ ⊢[PRAAx] rows p (comparison f F A m N x e) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m N x e) m)) :
    let R := multiply B (power (product (norms f) N (arg F m x)) e)
    Γ ⊢[PRAAx] nonzero R ⋏ integral p R :=
  comparison_in_lattice hp hm len hf ha hs base
    (lattice_of_rows hp hm hf (product_remainder_shape _ _ _ _) modulus reduced) hn

#print axioms comparison_in_lattice
#print axioms integral_comparison

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
