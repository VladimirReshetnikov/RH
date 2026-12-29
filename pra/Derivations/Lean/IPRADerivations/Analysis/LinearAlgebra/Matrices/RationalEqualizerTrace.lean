import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityVector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricNormZero
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Testing a self-adjoint matrix on an equalizer

On the image of E, left and right multiplication by X agree.
There the tensor test X ⊗ Xᵀ measures the squared norm of left
multiplication. The identity matrix in that image detects X. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalIdentityVector (vec zero_of_left)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq
  selfAdjoint_matKron symmetric_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMetricTraceInequalities (orthProjector selfAdjoint selfAdjoint_id zero_of_agreement)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X E m : PTm n}

def left (X m : PTm n) := matKron X (identityMat m) m m m m
def right (X m : PTm n) := matKron (identityMat m) (transpose X m m) m m m m
def pair (X Y m : PTm n) := matKron X (transpose Y m m) m m m m

ipra_subst left [subst_matKron,subst_identityMat]
ipra_subst right [subst_matKron,subst_identityMat,subst_transpose]
ipra_subst pair [subst_matKron,subst_transpose]

def agrees (X E m : PTm n) :=
  let d := m*m
  matEq (matMul (left X m) E d d d) (matMul (right X m) E d d d) d d

ipra_subst agrees [subst_matEq,subst_matMul,subst_left,subst_right,PTm.subst_mul]

theorem left_mul_right (X Y m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left X m) (right Y m) d d d) (pair X Y m) d d :=
  matEq_trans (matMul_matKron X (identityMat m) (identityMat m) (transpose Y m m) m m m m m m)
    (matKron_congr_matEq (matMul_id_right _ _ _) (matMul_id_left _ _ _))

theorem zero_of_equalizer_trace
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (he : Γ ⊢[PRAAx] orthProjector (matKron G H m m m m) E (m*m))
    (hx : Γ ⊢[PRAAx] selfAdjoint G X m)
    (comm : Γ ⊢[PRAAx] agrees X E m)
    (fix : Γ ⊢[PRAAx] matEq (matMul E (vec m) (m*m) (m*m) one) (vec m) (m*m) one)
    (h : let d := m*m
         Γ ⊢[PRAAx] rationalLE (matTrace (matMul (pair X X m) E d d d) d) scalarZero) :
    Γ ⊢[PRAAx] matEq X (zeroMat m m) m m := by
  let d := m*m
  have tr := matTrace_congr_matEq (Γ := Γ) (matMul_congr_left E d d d (left_mul_right X X m))
  have self := selfAdjoint_matKron _ _ _ _ _ _ hx (selfAdjoint_id H m)
  have z := zero_of_agreement (symmetric_matKron _ _ _ _ gs hs)
    (positivePivots_matKron _ _ _ _ gs gp hs hp) he self comm
    (rationalLE_congr tr.eqSymm (.eqRefl _) h)
  apply zero_of_left
  refine matEq_trans (matMul_congr_right (left X m) d d one (matEq_symm fix)) ?_
  exact ipra_chain matEq_trans [matEq_symm (matMul_assoc _ _ _ _ _ _ _),
    matMul_congr_left (vec m) d d one z, matMul_zero_left _ _ _ _]

#print axioms left_mul_right
#print axioms zero_of_equalizer_trace

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
