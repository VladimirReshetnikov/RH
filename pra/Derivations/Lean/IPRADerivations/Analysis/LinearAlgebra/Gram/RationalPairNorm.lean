import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairDet
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarNormProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairScale

/-! # A two-column Hermitian pairing in the regular representation

The diagonal and the upper right block determine the entire
pairing. A scalar identity in the star algebra now supplies the
norm equality for the full family of tests. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockHermitian isBlockHermitian_pullback
  determinant_eq_algNorm_blockAlgDet)
open RationalBlockSchur (blk blk_congr_matEq)
open RationalBorderScale (border)
open RationalDeterminantOrder (diagLe)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSelectedTests
open RationalStarAlgebraTraceForm (algStar algMul algNorm regRep starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N u δ D k b c d : PTm n}

def entries (s : TracePair n) (h N u : PTm n) :=
  let B := s.pairing h
  matEq (blk B zero zero h) (border N h) h h ⋏
    matEq (blk B zero one h) (scaleMat (natCode N) (regRep s.E h u) h h) h h ⋏
    matEq (blk B one one h) (border N h) h h

theorem of_entries (s : TracePair n) (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (cells : Γ ⊢[PRAAx] s.entries h N u)
    (eq : Γ ⊢[PRAAx] matEq (algMul s.E h (matSub s.a (algMul s.E h (algStar s.C h u) u) h one)
      (algMul s.E h δ (algStar s.C h δ))) D h one)
    (hk : Γ ⊢[PRAAx] le one k)
    (size : Γ ⊢[PRAAx] k*b ≐ pw N h*c)
    (minor : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h δ)) (natCode (k*d)))
    (term : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h D)) (natCode (pw c two))) :
    Γ ⊢[PRAAx] s.sizes h N b d := by
  unfold regular at reg
  ipra_rcases reg as ⟨field,star,nz,_,_,hy,_⟩
  have pull := isBlockHermitian_pullback _ _ _ _ _ _ _ _ star nz herm hy
  have rebracket := matMul_assoc (Γ := Γ) (starAdjoint (s.trace h) s.Y s.v two h)
    s.G s.Y (two*h) (s.v*h) (s.v*h) (two*h)
  have h₀ := Order.lt_succ_of_le (Γ := Γ) (zero_le one)
  have h₁ := Order.lt_succ_of_le (Γ := Γ) (le_refl one)
  have xy := cells.andE₂.andE₁
  have yx := lower_left star pull (matEq_trans (matEq_symm (blk_congr_matEq rebracket h₀ h₁)) xy)
  have full := pair_blocks cells.andE₁ xy
    (matEq_trans (blk_congr_matEq rebracket h₁ h₀) yx) cells.andE₂.andE₂
  refine .andI full.andE₁ (.andI cap ?_)
  have fieldPair := RationalBlockAlgebraDeterminant.isBlockAlgMat_congr_matEq
    (matEq_symm rebracket) pull.andE₁
  have norm := determinant_eq_algNorm_blockAlgDet _ _ _ _ _ field hh fieldPair
  exact normalize_pair hk size minor (rationalEq_trans (star_norm_product_abs star eq) term)
    (rationalEq_trans (rationalEq_symm norm) (pair_det full.andE₂))

#print axioms of_entries

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
