import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPartition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # Moving a pivot leftwards through an integral row

At each stage the original prefix precedes the pivot and the processed
suffix consists of zeros. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPivotRow

open_ipra
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_hcatMat)
open RationalBorderPairing (hcat_zero)
open RationalMatrixAlgebra
open RationalRowPrefix («prefix» subst_prefix full)
open RationalRowPartition (assoc empty_left empty_right)
open RationalSignedBlock (entry row entry_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (W k a i : PTm n) :=
  hcatMat (hcatMat («prefix» W k) (entry (ZT.ofNat a)) one k one) (zeroMat one i) one (k+one) i

def input (W m a : PTm n) := hcatMat W (entry (ZT.ofNat a)) one m one

def output (a m : PTm n) := hcatMat (entry (ZT.ofNat a)) (zeroMat one m) one one m

ipra_subst stage [subst_hcatMat,subst_prefix,subst_zeroMat,entry,RationalSingleBlock.subst_single,
  RationalIntegerNormalization.subst_integerCode]
ipra_subst input [subst_hcatMat,entry,RationalSingleBlock.subst_single,
  RationalIntegerNormalization.subst_integerCode]
ipra_subst output [subst_hcatMat,subst_zeroMat,entry,RationalSingleBlock.subst_single,
  RationalIntegerNormalization.subst_integerCode]

theorem initial (W m a : PTm n) :
    Γ ⊢[PRAAx] matEq (input W m a) (stage W m a zero) one (m+one) :=
  matEq_trans (matEq_hcatMat (matEq_symm (full W m)) (matEq_refl _ one one))
    (matEq_symm (empty_right _ _ one (m+one)))

theorem final (W a m : PTm n) :
    Γ ⊢[PRAAx] matEq (stage W zero a m) (output a m) one (m+one) := by
  unfold stage output
  ipra_rw [zero_add one,add_comm m one] using [subst_matEq,subst_hcatMat]
  exact matEq_hcatMat (empty_left _ _ one one) (matEq_refl _ one m)

private theorem gather (X A Z j i : PTm n) (hz : Γ ⊢[PRAAx] matEq Z (zeroMat one one) one one) :
    Γ ⊢[PRAAx] matEq
      (hcatMat (hcatMat X (hcatMat A Z one one one) one j (one+one)) (zeroMat one i) one (j+(one+one)) i)
      (hcatMat (hcatMat X A one j one) (zeroMat one (i+one)) one (j+one) (i+one)) one (j+(one+one)+i) := by
  ipra_rw [← add_assoc j one one,add_comm i one] using [subst_matEq,subst_hcatMat,subst_zeroMat]
  refine matEq_trans (matEq_hcatMat (matEq_symm (assoc X A Z one j one one)) (matEq_refl _ one i)) ?_
  refine matEq_trans (assoc _ Z _ one (j+one) one i) ?_
  ipra_rw [add_assoc (j+one) one i] using [subst_matEq]
  exact matEq_hcatMat (matEq_refl _ one (j+one))
    (matEq_trans (matEq_hcatMat hz (matEq_refl _ one i)) (hcat_zero one one i))

theorem regroup (W j a i : PTm n) :
    Γ ⊢[PRAAx] matEq
      (hcatMat (hcatMat («prefix» W j) (row (ZT.ofNat a) (ZT.ofNat zero)) one j (one+one))
        (zeroMat one i) one (j+(one+one)) i)
      (stage W j a (i+one)) one (j+(one+one)+i) :=
  gather _ _ _ j i entry_zero

#print axioms initial
#print axioms final
#print axioms regroup

end LeanProofs.IPRA.Analysis.RationalPivotRow
