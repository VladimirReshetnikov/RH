import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTranslationOrigin

/-! # Orthonormal Gaussian columns and the identity compression

The Gram equation on the realified columns suffices both for the
value at the identity and for the vanishing of the unitarity defect
of a square table. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_order)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalMatrixFamilies (hs_zero_left)
open RationalMatrixTraceAndProjectors (matSub_self matSub_congr_matEq)
open RationalRealification (adjoint_product realify_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {W V m s u : PTm n}

def orthonormal (W m s : PTm n) :=
  let k := s*two
  matEq (matMul (sourceAdjoint (identityMat m) W m s) (realified W m s) k (m*two) k)
    (identityMat k) k k

ipra_subst orthonormal [subst_matEq,subst_matMul,subst_sourceAdjoint,subst_realified,subst_identityMat]

theorem compression_identity (hu : Γ ⊢[PRAAx] matEq (inst2 U zero u) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] orthonormal W m s) :
    let t := orbitData (identityMat m) W m s u
    Γ ⊢[PRAAx] matEq (realified (inst2 (compressions U) zero t) s s)
      (identityMat (s*two)) (s*two) (s*two) := by
  intro t
  unfold t
  ipra_rw [compressions_at] using [subst_matEq,subst_realified]
  refine matEq_trans (matEq_symm (compressed_realified _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ ?_) h)
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_trans
    (matKron_congr_matEq hu (matEq_refl _ _ _)) (matKron_id m two))) (matMul_id_right _ _ _)

theorem defect_zero (h : Γ ⊢[PRAAx] orthonormal V s s) :
    let k := s*two
    Γ ⊢[PRAAx] matEq (zeroMat k k) (realified (defect V s) s s) k k := by
  intro k
  let X := RationalGaussianProduct.project V s s
  let Y := imaginary V s s
  have e := adjoint_product (Γ := Γ) (identityMat s) X Y X Y s s (sym s) (pivots s)
  have parts := parts_adjoint_product (coordinates (Γ := Γ) V s s) (coordinates V s s)
  refine matEq_trans (matEq_symm (matSub_self (identityMat k) k k)) (realizes_sub ?_ ?_)
  · exact matEq_symm (matEq_trans (realified_of_parts (parts_id s)) (realify_id s))
  exact matEq_trans (matEq_symm h) (matEq_trans e (matEq_symm (realified_of_parts parts)))

theorem defect_price (d b : PTm n) (h : Γ ⊢[PRAAx] orthonormal V s s) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (total (defect V s) s s)) (natCode b) := by
  apply total_of_norm (defect_zero h)
  exact rationalLE_congr ((multiply_congr (.eqRefl _) (hs_zero_left _ _ _ _)).eqTrans
    (natCode_multiply _ _)).eqSymm (.eqRefl _)
    (natCode_order _ _ (le_congr (mul_zero d).eqSymm (.eqRefl _) (zero_le _)))

#print axioms compression_identity
#print axioms defect_zero
#print axioms defect_price

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
