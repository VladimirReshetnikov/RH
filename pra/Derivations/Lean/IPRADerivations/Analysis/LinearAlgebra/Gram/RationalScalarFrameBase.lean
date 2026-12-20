import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeCoordinates

/-! # Transport a scalar table and its commuting endomorphisms by a change of basis -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {K L X Y E u v h j z : PTm n}

variable {C A B T : PTm n}

open OrbitMap (restrictAction subst_restrictAction)
variable {U b p q J : PTm n}

open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

def transportedAction (K X q h : PTm n) :=
  restrictAction K (ratInv X q) X q q h

def conjugateMap (X A q : PTm n) :=
  matMul X (matMul A (ratInv X q) q q q) q q q

theorem invertible_retract (K h : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] scalarRetract K X (ratInv X q) q q h :=
  .andI (ratInv_mul_left X q nz)
    (respects_congr (respects_identity K q h) (matEq_symm (ratInv_mul_right X q nz)))

theorem transport_respects (K h : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] respects K (transportedAction K X q h) X q h :=
  retract_inclusion (invertible_retract K h nz)

theorem conjugate_cancel (A : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv X q) (matMul (conjugateMap X A q) X q q q) q q q) A q q := by
  let B := matMul A (ratInv X q) q q q
  have left := ratInv_mul_left X q nz
  have right := matMul_inverse_pair_right A q left
  have cut := matMul_replace_right X q right
  exact matEq_trans (matMul_congr_right _ q q q cut)
    (matMul_inverse_pair_left A q left)

theorem transport_commutes (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (ok : Γ ⊢[PRAAx] respects K K (conjugateMap X A q) q h) :
    Γ ⊢[PRAAx] respects (transportedAction K X q h) (transportedAction K X q h) A q h :=
  respects_congr (respects_mul (retract_projection (invertible_retract K h nz))
    (respects_mul ok (transport_respects K h nz))) (conjugate_cancel A nz)

#print axioms transport_respects
#print axioms transport_commutes

end LeanProofs.IPRA.Analysis.RationalSplitColumn
