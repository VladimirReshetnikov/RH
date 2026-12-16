import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # Orthogonality from separation in the target space

A self-adjoint map can pass from one side of the pairing to the
other. For a left action this uses neither metric inverse laws nor
positivity of the metrics. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matEq_symm matMul matMul_assoc
  matMul_congr_left matMul_congr_right)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_zero)
open RationalPositiveDefiniteInverse (ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H P A B M N : PTm n}

theorem hsInner_transfer_left (H A B N : PTm n) (hP : Γ ⊢[PRAAx] selfAdjoint G P M) :
    Γ ⊢[PRAAx] hsInner G H (matMul P A M M N) B M N ≐ hsInner G H A (matMul P B M M N) M N := by
  let U := ratInv H N
  let V := matMul U (transpose A M N) N N M
  have prod : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right U N N M (transpose_matMul P A M M N))
    (matEq_symm (matMul_assoc U (transpose A M N) (transpose P M M) N N M M))
  have adj : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G H (matMul P A M M N) M N)
      (matMul (rectMetricAdjoint G H A M N) P N M M) N M :=
    matEq_trans (matMul_congr_left G N M M prod)
      (matEq_trans (matMul_assoc V _ G N M M M)
        (matEq_trans (matMul_congr_right V N M M (matEq_symm hP))
          (matEq_symm (matMul_assoc V G P N M M M))))
  exact matTrace_congr_matEq (matEq_trans (matMul_congr_left B N M N adj)
    (matMul_assoc _ P B N M M N))

theorem separated_left_eq (hP : Γ ⊢[PRAAx] selfAdjoint G P M)
    (ha : Γ ⊢[PRAAx] matEq (matMul P A M M N) A M N)
    (hb : Γ ⊢[PRAAx] matEq (matMul P B M M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] hsInner G H A B M N ≐ natCode zero := by
  refine (hsInner_congr_matEq (matEq_symm ha) (matEq_refl B M N)).eqTrans ?_
  refine (hsInner_transfer_left H A B N hP).eqTrans ?_
  refine (hsInner_congr_matEq (matEq_refl A M N) hb).eqTrans ?_
  exact (matTrace_congr_matEq (matMul_zero_right _ _ _ _)).eqTrans (matTrace_zero N)

theorem separated_left (hP : Γ ⊢[PRAAx] orthProjector G P M)
    (ha : Γ ⊢[PRAAx] matEq (matMul P A M M N) A M N)
    (hb : Γ ⊢[PRAAx] matEq (matMul P B M M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] rationalLE (hsInner G H A B M N) (natCode zero) :=
  rationalLE_congr (separated_left_eq hP.andE₂ ha hb).eqSymm (.eqRefl _) (reflexive _)

#print axioms separated_left

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
