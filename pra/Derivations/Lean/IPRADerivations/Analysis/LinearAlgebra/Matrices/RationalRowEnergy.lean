import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

/-! # Testing a Gram matrix by its trace against a family of columns

For S = XᵀX the trace of VᵀSV is the squared Hilbert–Schmidt norm
of XV. Thus nonpositive trace forces X to kill every column of V. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (hsNormSq hsInner hsNormSq_nonneg zero_of_hsNormSq)
open RationalRealification (adjoint_id_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S X V m : PTm n}

def rowEnergy (S V m : PTm n) :=
  matTrace (matMul (transpose V m m) (matMul S V m m m) m m m) m

ipra_subst rowEnergy [subst_matTrace,subst_matMul,subst_transpose]

theorem rowEnergy_gram (X V m : PTm n) :
    Γ ⊢[PRAAx] rowEnergy (matMul (transpose X m m) X m m m) V m ≐
      hsNormSq (identityMat m) (identityMat m) (matMul X V m m m) m m := by
  unfold rowEnergy hsNormSq hsInner
  apply matTrace_congr_matEq
  ipra_mat_mul [adjoint_id_metric (matMul X V m m m) m m, transpose_matMul X V m m m]

theorem rowEnergy_gram_nonneg (X V m : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (rowEnergy (matMul (transpose X m m) X m m m) V m) :=
  rationalLE_congr (.eqRefl _) (rowEnergy_gram X V m).eqSymm
    (hsNormSq_nonneg _ _ _ _ _ (sym m) (pivots m) (sym m) (pivots m))

theorem zero_of_rowEnergy_gram
    (h : Γ ⊢[PRAAx] rationalLE (rowEnergy (matMul (transpose X m m) X m m m) V m) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul X V m m m) (zeroMat m m) m m :=
  zero_of_hsNormSq (rationalLE_congr (rowEnergy_gram X V m) (.eqRefl _) h)

theorem rowEnergy_of_kill (h : Γ ⊢[PRAAx] matEq (matMul S V m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] rationalLE (rowEnergy S V m) scalarZero := by
  have e := matEq_trans (matMul_congr_right (transpose V m m) m m m h) (matMul_zero_right _ _ _ _)
  have z := (matTrace_congr_matEq e).eqTrans (matTrace_zero m)
  exact rationalLE_congr z.eqSymm (.eqRefl _) (reflexive _)

#print axioms rowEnergy_gram
#print axioms rowEnergy_gram_nonneg
#print axioms zero_of_rowEnergy_gram
#print axioms rowEnergy_of_kill

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
