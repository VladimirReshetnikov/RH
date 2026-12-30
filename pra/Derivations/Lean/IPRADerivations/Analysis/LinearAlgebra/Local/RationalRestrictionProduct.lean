import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResponseOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedColumns

/-! # Clearing a product on its actual input spaces

For a map W R acting on the span of V, charge R on that span and W
on any space containing the image R V. This also bounds the order
of the determinant of the induced endomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalFullRankSolver (leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalLattice (rowBasis rowBasisSpan rowBasisCoord width_le rowBasis_span_eq
  rowBasisCoord_integral row_basis_full)
open RationalLocalOptimalCarry (clearCost_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W V R T m b k : PTm n}

theorem restriction_product {d F X : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (hf : Γ ⊢[PRAAx] fullColumns F b d)
    (image : Γ ⊢[PRAAx] matEq (matMul F X b d k) (matMul R V b m k) b k) :
    Γ ⊢[PRAAx] le (restrictionCost p (matMul W R m b m) V m m k)
      (restrictionCost p W F m b d + restrictionCost p R V b m k) := by
  let S := rowBasisSpan p V m k
  let Z := leftInverse (rowBasis p V m k) k k
  let K := rowBasisSpan p F b d
  let L := rowBasisCoord p F b d
  let Y := matMul R S b m k
  have inv := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ (row_basis_full hp hv))
  have span : Γ ⊢[PRAAx] matEq (matMul V Z m k k) S m k :=
    matEq_trans (matMul_congr_left Z m k k (rowBasis_span_eq p V m k hp (width_le hv)))
      (matMul_inverse_pair_right S m inv)
  have input : Γ ⊢[PRAAx] matEq (matMul F (matMul X Z d k k) b d k) Y b k :=
    ipra_chain matEq_trans [matEq_symm (matMul_assoc F X Z b d k k),
      matMul_congr_left Z b k k image,matMul_assoc R V Z b m k k,matMul_congr_right R b m k span]
  have read := span_coordinates hp (width_le hf) input
  have eq : Γ ⊢[PRAAx] matEq (matMul (matMul W R m b m) S m m k)
      (matMul (matMul W K m b d) (matMul L Y d b k) m d k) m k :=
    ipra_chain matEq_trans [matMul_assoc W R S m b m k,
    matMul_congr_right W m b k read,matEq_symm (matMul_assoc W K (matMul L Y d b k) m b d k)]
  have bound := cost_product p (matMul W K m b d) (matMul L Y d b k) m d k hp
  have extra := cost_integral_left p L Y d b k hp (rowBasisCoord_integral p F b d hp (width_le hf))
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq).eqSymm (.eqRefl _)
    (le_trans bound (Common.add_le_add (le_refl _) extra))

theorem det_floor_of_product {d F X : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (hf : Γ ⊢[PRAAx] fullColumns F b d)
    (image : Γ ⊢[PRAAx] matEq (matMul F X b d k) (matMul R V b m k) b k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (restrictionCost p W F m b d + restrictionCost p R V b m k))
      (value p (determinant T k)) := by
  let A := matMul W R m b m
  have id := matMul_id_left (Γ := Γ) V m k
  have same := matEq_trans (matMul_id_right V m k) (matEq_symm id)
  have h := matEq_trans act (matEq_trans (matEq_symm (matMul_assoc W R V m b m k))
    (matMul_congr_right A m m k (matEq_symm id)))
  have paid := det_floor_of_image hp hv hv (integralRect_identityMat p m hp) same h nz
  have bound := restriction_product (W := W) hp hv hf image
  ipra_zle [A] zsl paid + sl bound


theorem det_floor_of_factors
    (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul R V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (clearCost p W m b + clearCost p R b m))
      (value p (determinant T k)) := by
  have hf := response_full hv act nz
  have floor := det_floor_of_product hp hv hf (matMul_id_right (matMul R V b m k) b k) act nz
  have l := restriction_le_ambient W (matMul R V b m k) m hp (width_le hf)
  have r := restriction_le_ambient R V b hp (width_le hv)
  ipra_zle zsl floor + sl l + sl r

#print axioms restriction_product
#print axioms det_floor_of_product
#print axioms det_floor_of_factors

end LeanProofs.IPRA.Analysis.RationalLocalClearing
