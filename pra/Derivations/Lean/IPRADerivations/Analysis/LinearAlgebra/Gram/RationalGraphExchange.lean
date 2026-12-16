import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Exchanging the lower blocks of two pairings

Adding the sum of both lower blocks to each difference cancels
one term on either side. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq)
open RationalBorderMetric (cross_vcat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matAdd_sub_cancel)
open RationalMetricPairing (pairing matSub_common_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sub_add_exchange (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A B m k) (matAdd C D m k) m k)
      (matSub (matSub A D m k) (matSub C B m k) m k) m k := by
  have restore (X Y Z : PTm n) : Γ ⊢[PRAAx]
      matEq (matAdd (matAdd Y Z m k) (matSub X Z m k) m k) (matAdd X Y m k) m k := by
    have cancel := matEq_trans (matAdd_comm (Γ := Γ) Z (matSub X Z m k) m k) (matAdd_sub_cancel X Z m k)
    exact matEq_trans (matAdd_assoc Y Z _ m k) (matEq_trans
      (matAdd_congr_matEq (matEq_refl Y m k) cancel) (matAdd_comm Y X m k))
  have right := matEq_trans (matAdd_congr_matEq (matAdd_comm B D m k) (matEq_refl (matSub C B m k) m k))
    (restore C D B)
  exact matEq_trans (matEq_symm (matSub_congr_matEq (restore A B D) right))
    (matSub_common_left (matAdd B D m k) _ _ m k)

theorem exchange (J C X T X' T' Y Z Y' Z' p h d : PTm n) :
    let H := blockDiagMat J C p h
    Γ ⊢[PRAAx] matEq
      (matSub (pairing H (vcatMat X T p h d) (vcatMat X' T' p h d) (p+h) d)
        (pairing H (vcatMat Y Z p h d) (vcatMat Y' Z' p h d) (p+h) d) d d)
      (matSub (matSub (pairing J X X' p d) (pairing C Z Z' h d) d d)
        (matSub (pairing J Y Y' p d) (pairing C T T' h d) d d) d d) d d :=
  matEq_trans (matSub_congr_matEq (cross_vcat J C X T X' T' p h d d) (cross_vcat J C Y Z Y' Z' p h d d))
    (sub_add_exchange _ _ _ _ d d)

#print axioms sub_add_exchange
#print axioms exchange

end LeanProofs.IPRA.Analysis.RationalMetricGraph
