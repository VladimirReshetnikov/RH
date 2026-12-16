import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBezoutStep

/-! # A signed Bézout step inside an integral row -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPivotRow

open_ipra
open LeanProofs.IPRA.Foundations.SignedBezout (g)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockTriangular (matEq_hcatMat zeroMat)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalRowBlocks (extend extend_middle)
open RationalRowPartition (assoc)
open RationalRowPrefix («prefix» coeff)
open RationalSignedBlock (entry row turn)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W m j a : PTm n}

/-- Put the current pivot and its left neighbor in the same two-column block. -/
theorem expose (a i : PTm n)
    (iw : Γ ⊢[PRAAx] integerRect W one m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (stage W (j+one) a i)
      (hcatMat (hcatMat («prefix» W j) (row (coeff W j) (ZT.ofNat a)) one j (one+one))
        (zeroMat one i) one (j+(one+one)) i) one (j+(one+one)+i) := by
  have e := add_assoc (Γ := Γ) j one one
  have pair := matEq_trans (matEq_hcatMat (RationalRowPrefix.split iw hj)
    (matEq_refl (entry (ZT.ofNat a)) one one)) (assoc _ _ _ one j one one)
  unfold stage
  ipra_rw [e] using [subst_matEq,subst_hcatMat]
  exact matEq_hcatMat (matEq_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) e pair)
    (matEq_refl (zeroMat one i) one i)

theorem step (i : PTm n)
    (iw : Γ ⊢[PRAAx] integerRect W one m) (hj : Γ ⊢[PRAAx] lt j m) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] matEq (matMul (stage W (j+one) a i) (extend (turn a (coeff W j)) j (one+one) i)
      one (j+(one+one)+i) (j+(one+one)+i))
      (stage W j (g a (coeff W j)) (i+one)) one (j+(one+one)+i) :=
  matEq_trans (matMul_congr_left _ one _ _ (expose a i iw hj))
    (matEq_trans (extend_middle _ _ j i (RationalSignedBlock.reduce a (coeff W j) ha))
      (regroup W j _ i))

#print axioms step

end LeanProofs.IPRA.Analysis.RationalPivotRow
