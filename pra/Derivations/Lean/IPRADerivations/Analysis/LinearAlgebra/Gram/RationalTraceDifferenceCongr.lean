import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Transport the mixed difference identity to equivalent matrix presentations -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd_congr_matEq subst_matAdd)
open RationalKroneckerProduct (matMul_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq subst_matSub)
open RationalMetricPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G G' H H' U U' V V' P P' Q Q' J J' K K' R R' S S' L T a b r s : PTm n}

ipra_subst differenceIdentity [subst_matEq,subst_pairingDifference,subst_matAdd,subst_matSub,
  subst_matMul,subst_transpose]

theorem pairing_congr (g : Γ ⊢[PRAAx] matEq G G' b b)
    (p : Γ ⊢[PRAAx] matEq P P' b a) (q : Γ ⊢[PRAAx] matEq Q Q' b a) :
    Γ ⊢[PRAAx] matEq (pairing G P Q b a) (pairing G' P' Q' b a) a a :=
  matMul_congr_matEq (matMul_congr_matEq (transpose_congr_matEq p) g) q

theorem difference_congr (g : Γ ⊢[PRAAx] matEq G G' b b) (h : Γ ⊢[PRAAx] matEq H H' b b)
    (u : Γ ⊢[PRAAx] matEq U U' b b) (v : Γ ⊢[PRAAx] matEq V V' b b)
    (p : Γ ⊢[PRAAx] matEq P P' b a) (q : Γ ⊢[PRAAx] matEq Q Q' b a)
    (j : Γ ⊢[PRAAx] matEq J J' a a) (k : Γ ⊢[PRAAx] matEq K K' a a)
    (x : Γ ⊢[PRAAx] matEq R R' r a) (y : Γ ⊢[PRAAx] matEq S S' s a)
    (ok : Γ ⊢[PRAAx] differenceIdentity G H U V P Q J K R S L T a b r s) :
    Γ ⊢[PRAAx] differenceIdentity G' H' U' V' P' Q' J' K' R' S' L T a b r s := by
  have left := pairing_congr h p q
  have right := pairing_congr g (matMul_congr_matEq u p) (matMul_congr_matEq v q)
  refine matEq_trans (matEq_symm (matSub_congr_matEq left right)) (matEq_trans ok ?_)
  exact matAdd_congr_matEq (matSub_congr_matEq j (matMul_congr_matEq j k))
    (matAdd_congr_matEq (matMul_congr_left L a r a (transpose_congr_matEq x))
      (matMul_congr_right T a s a y))

#print axioms pairing_congr
#print axioms difference_congr

end LeanProofs.IPRA.Analysis.PairedDiscriminants
