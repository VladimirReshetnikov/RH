import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransport

/-! # Clearing only the allowed input space

Suppose that V C = P U V and U is integral at p. If U V takes values
in the span of F, it suffices to clear P on the integral columns of
that span. The local row bases of V and F provide integral coordinates
for U and recover C in a conjugate basis, without changing det C. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan subst_rowBasisSpan
  rowBasisCoord_integral rowBasis_span_eq width_le row_basis_full row_transport)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p V C P U F X m k b d : PTm n}

/-- The columns of rowBasisSpan form an integral basis of the saturated span. -/
def restrictionCost (p P F m b d : PTm n) :=
  clearCost p (matMul P (rowBasisSpan p F b d) m b d) m d

ipra_subst restrictionCost [subst_clearCost,subst_matMul,subst_rowBasisSpan]

private theorem read_span (Z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F b d)
    (image : Γ ⊢[PRAAx] matEq (matMul F X b d k) (matMul U V b m k) b k) :
    let S := rowBasisSpan p F b d
    let Y := matMul (matMul (rowBasis p F b d) X d d k) Z d k k
    Γ ⊢[PRAAx] matEq (matMul (matMul U V b m k) Z b k k) (matMul S Y b d k) b k := by
  intro S Y
  let E := rowBasis p F b d
  have f := rowBasis_span_eq p F b d hp (width_le hf)
  have eq := matEq_trans (matEq_symm image)
    (matEq_trans (matMul_congr_left X b d k f) (matMul_assoc S E X b d d k))
  exact matEq_trans (matMul_congr_left Z b k k eq) (matMul_assoc S _ Z b d k k)

variable (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
  (hf : Γ ⊢[PRAAx] fullColumns F b d) (hu : Γ ⊢[PRAAx] integralRect p U b m)
  (image : Γ ⊢[PRAAx] matEq (matMul F X b d k) (matMul U V b m k) b k)
  (act : Γ ⊢[PRAAx] matEq (matMul V C m k k) (matMul P (matMul U V b m k) m b k) m k)

include hp hv hf hu image act

theorem cost_of_image :
    let E := rowBasis p V m k
    let Z := leftInverse E k k
    Γ ⊢[PRAAx] le (clearCost p (matMul (matMul E C k k k) Z k k k) k k)
      (restrictionCost p P F m b d) := by
  intro E Z
  let Q := rowBasisCoord p V m k
  let S := rowBasisSpan p F b d
  let Y := matMul (matMul (rowBasis p F b d) X d d k) Z d k k
  let T := matMul P S m b d
  have action : Γ ⊢[PRAAx] matEq (matMul (matMul V C m k k) Z m k k) (matMul T Y m d k) m k :=
    matEq_trans (matMul_congr_left Z m k k act)
      (matEq_trans (matMul_assoc P _ Z m b k k)
        (matEq_trans (matMul_congr_right P m b k (read_span Z hp hf image))
          (matEq_symm (matMul_assoc P S Y m b d k))))
  have eq := matEq_trans (matMul_congr_left Z k k k (matMul_assoc Q V C k m k k))
    (matEq_trans (matMul_assoc Q _ Z k m k k) (matMul_congr_right Q k m k action))
  have i := rowBasisCoord_integral p V m k hp (width_le hv)
  have j := row_transport hp hf hv image hu
  exact le_congr (clearCost_congr_matEq p _ _ _ _ hp eq).eqSymm (.eqRefl _)
    (le_trans (cost_integral_left p Q _ k m k hp i) (cost_integral_right p T Y m d k hp j))

theorem det_floor_of_image (hc : Γ ⊢[PRAAx] nonzero (determinant C k)) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (restrictionCost p P F m b d)) (value p (determinant C k)) := by
  let E := rowBasis p V m k
  let Z := leftInverse E k k
  have inv := right_of_equal_width (.eqRefl _) (left_inverse E k k (row_basis_full hp hv))
  have eq := congr_value p _ _ hp hc (determinant_conj_inv E Z C k inv)
  have floor := det_floor hp eq.andE₁
  have cost := cost_of_image hp hv hf hu image act
  ipra_zle zsl floor + sl cost with -ZT.toZ_eq eq.andE₂

#print axioms cost_of_image
#print axioms det_floor_of_image

end LeanProofs.IPRA.Analysis.RationalLocalClearing
