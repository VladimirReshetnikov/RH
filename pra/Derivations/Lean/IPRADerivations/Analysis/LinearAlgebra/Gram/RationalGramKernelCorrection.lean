import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricCorrection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement

/-! # Extend an equality of symmetric forms on a kernel

A symmetric difference that vanishes on the kernel of Q has the form
QᵀL + LᵀQ. Use the inner inverse to factor on the right, factor the
remaining part on the left, then average the two multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 770000

namespace LeanProofs.IPRA.Analysis.RationalKernelGram

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd matAdd_comm matAdd_congr_matEq matAdd_zero_right)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalInnerInverse (kernel kernel_zero decompose factor_zero correction)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matSub_self matAdd_sub_cancel transpose_matSub)
open RationalMetricGraph (symPair averageRows symmetrize)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M A B Q k m L : PTm n}

def multiplier (M Q k m : PTm n) :=
  let R := kernel Q k m
  let C := correction (transpose (matMul M R m m m) m m) Q m k m
  let Z := correction M Q m k m
  averageRows (transpose C m k) (transpose Z m k) k m

theorem factor (sym : Γ ⊢[PRAAx] matEq (transpose M m m) M m m)
    (vanish : Γ ⊢[PRAAx] matEq (metricGram M (kernel Q k m) m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq M (symPair Q (multiplier M Q k m) k m) m m := by
  let R := kernel Q k m
  let X := matMul M R m m m
  let C := correction (transpose X m m) Q m k m
  let Z := correction M Q m k m
  have flip := matEq_trans (transpose_matMul M R m m m) (matMul_congr_right _ m m m sym)
  have back := factor_zero (matEq_trans (matMul_congr_left R m m m flip) vanish)
  have left := matEq_trans (matEq_symm (transpose_transpose X m m))
    (matEq_trans (transpose_congr_matEq back) (transpose_matMul C Q m k m))
  have right := matMul_congr_left Q m k m (matEq_symm (transpose_transpose (Γ := Γ) Z m k))
  exact symmetrize sym (matEq_trans (decompose M Q m k m) (matAdd_congr_matEq left right))

def sameRestriction (A B Q k m : PTm n) :=
  let R := kernel Q k m
  matEq (metricGram A R m m) (metricGram B R m m) m m

theorem restrict (h : Γ ⊢[PRAAx] matEq A (matAdd B (symPair Q L k m) m m) m m) :
    Γ ⊢[PRAAx] sameRestriction A B Q k m := by
  let R := kernel Q k m
  exact matEq_trans (metricGram_congr_matEq h (matEq_refl R m m))
    (matEq_trans (metricGram_add_metric _ _ R m m)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (correction_zero L (kernel_zero Q k m)))
        (matAdd_zero_right _ m m)))

theorem extend (sa : Γ ⊢[PRAAx] symmetric A m) (sb : Γ ⊢[PRAAx] symmetric B m)
    (h : Γ ⊢[PRAAx] sameRestriction A B Q k m) :
    let L := multiplier (matSub A B m m) Q k m
    Γ ⊢[PRAAx] matEq A (matAdd B (symPair Q L k m) m m) m m := by
  intro L
  let R := kernel Q k m
  have sym := matEq_trans (transpose_matSub A B m m)
    (matSub_congr_matEq (symmetric_to_matEq_transpose sa) (symmetric_to_matEq_transpose sb))
  have split := matEq_trans (matMul_congr_left R m m m
    (matMul_sub_right (Γ := Γ) (transpose R m m) A B m m m)) (matMul_sub_left _ _ R m m m)
  have z := matEq_trans split (matEq_trans (matSub_congr_matEq h (matEq_refl _ _ _)) (matSub_self _ m m))
  exact matEq_trans (matEq_symm (matAdd_sub_cancel A B m m))
    (matEq_trans (matAdd_comm _ B m m) (matAdd_congr_matEq (matEq_refl _ _ _) (factor sym z)))

#print axioms factor
#print axioms restrict
#print axioms extend

end LeanProofs.IPRA.Analysis.RationalKernelGram
