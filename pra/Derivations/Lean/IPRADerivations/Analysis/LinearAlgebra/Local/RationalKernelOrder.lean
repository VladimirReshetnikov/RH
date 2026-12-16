import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIndex

/-! # Exact determinant product for a congruence kernel

The identity also holds at level zero. A positive level forces both
integer determinants to be nonzero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBorderScale (border subst_border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralBlocks (integer_hcat integer_stack integer_border)
open RationalMatrixAlgebra (matEq_trans matEq_symm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M S p r W R U q : PTm n}

def combined (W M U p q : PTm n) :=
  vcatMat U (hcatMat W (border M q) q p q) p q (p+q)

ipra_subst combined [subst_vcatMat,subst_hcatMat,subst_border]

theorem combined_integer (h : Γ ⊢[PRAAx] levelRestriction M S p r W R U q) :
    Γ ⊢[PRAAx] integerMatrix (combined W M U p q) (p+q) := by
  unfold levelRestriction at h
  ipra_rcases h as ⟨_,_,iw,iu,_,_⟩
  exact integer_stack U _ p q iu (integer_hcat iw (integer_border M q))

theorem order_eq (h : Γ ⊢[PRAAx] levelRestriction M S p r W R U q) :
    Γ ⊢[PRAAx] magnitude (determinant (combined W M U p q) (p+q)) *
      magnitude (determinant S p) ≐ pw M q := by
  have int := combined_integer h
  unfold levelRestriction at h
  ipra_rcases h as ⟨_,is,_,_,eq,inv⟩
  have rows := matEq_trans eq (matEq_symm (scalar_rows M R p q))
  have prod := kernel_product U _ S _ (border M q) p q inv
    (annihilate _ _ _ _ _ _ rows) (recover_last W _ p q)
  exact magnitude_product int is prod (border_abs M q)

theorem regular (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] levelRestriction M S p r W R U q) :
    Γ ⊢[PRAAx] nonzero (determinant (combined W M U p q) (p+q)) ⋏ nonzero (determinant S p) := by
  have pos := le_congr (.eqRefl _) (order_eq h).eqSymm (pw_one_le hm q)
  exact .andI (OrderTactics.one_le_of_mul_left pos) (OrderTactics.one_le_of_mul_right pos)

#print axioms order_eq
#print axioms regular

end LeanProofs.IPRA.Analysis.RationalKernelProduct
