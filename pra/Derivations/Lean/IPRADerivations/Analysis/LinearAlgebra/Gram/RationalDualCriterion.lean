import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualWitness

/-! # The scalar factor in a bounded inverse

The identity itself gives a Gram partner for a positive integral
multiple of the identity. This also handles the one-dimensional
base of a sequence of tensor products. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode_order)
open RationalArgmin (rationalLE_congr subst_rationalLE)
open RationalBorderScale (border subst_border)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem identity_cap (m : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] diagLe (identityMat m) (border N m) m := by
  unfold diagLe
  ipra_enter [hi] with [hn] using [subst_cell,subst_identityMat,subst_border,subst_rationalLE]
  exact rationalLE_congr (identityMat_diag _ _ _ hi hi (.eqRefl _)).eqSymm
    (border_diag_at _ hi).eqSymm (natCode_order _ _ hn)

theorem dual_scalar (m : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] dualWitness (border N m) (identityMat m) m m N := by
  have gram := metricGram_id_basis (Γ := Γ) (identityMat m) m
  exact .andI hn (.andI (matEq_trans (matMul_congr_right _ m m m gram) (matMul_id_right _ m m))
    (diagLe_congr (matEq_symm gram) (matEq_refl _ m m) (identity_cap m hn)))

#print axioms identity_cap
#print axioms dual_scalar

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
