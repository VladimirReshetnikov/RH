import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRemovalGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Retraction in the two Gram matrices of a bordered comparison

The last columns P stay fixed. The correction in the reduced metric
depends only on their pairings with the complementary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matAdd_congr_matEq)
open RationalBorderPairing (pairing_rows)
open RationalFrameIndex (removeColumns read_remove)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalSplit (cross_symm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J W P V U b p q m k : PTm n}

theorem remove_bordered (C R : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q) :
    Γ ⊢[PRAAx] matEq (bordered J C (removeColumns W U R b p k) P b p q)
      (bordered J C W P b p q) (p+q) (p+q) := by
  let X := removeColumns W U R b p k
  refine matAdd_congr_matEq ?_ (matEq_refl _ _ _)
  refine matEq_trans (pairing_rows J X P (hcatMat X P b p q) b p q (p+q))
    (matEq_trans (matEq_vcatMat ?_ ?_)
      (matEq_symm (pairing_rows J W P (hcatMat W P b p q) b p q (p+q))))
  · exact matEq_trans (matMul_hcat_right _ X P p b p q)
      (matEq_trans (matEq_hcatMat (remove_gram R sj uu uw) (remove_left W R p up))
        (matEq_symm (matMul_hcat_right _ W P p b p q)))
  exact matEq_trans (matMul_hcat_right _ X P q b p q)
    (matEq_trans (matEq_hcatMat (read_remove W R p (cross_symm _ _ _ _ _ _ sj up))
      (matEq_refl _ q q)) (matEq_symm (matMul_hcat_right _ W P q b p q)))

theorem remove_reduced (C R : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q)
    (uv : Γ ⊢[PRAAx] matEq (cross J U V b k m) (zeroMat k m) k m) :
    Γ ⊢[PRAAx] matEq (reduced J C P (removeColumns V U R b m k) b q m)
      (reduced J C P V b q m) m m :=
  matAdd_congr_matEq (remove_gram R sj uu uv) (metricGram_congr_matEq (matEq_refl _ _ _)
    (read_remove V R m (cross_symm _ _ _ _ _ _ sj up)))

#print axioms remove_bordered
#print axioms remove_reduced

end LeanProofs.IPRA.Analysis.RationalBorderMetric
