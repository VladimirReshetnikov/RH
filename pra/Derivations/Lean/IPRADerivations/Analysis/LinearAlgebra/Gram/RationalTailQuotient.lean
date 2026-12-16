import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelDifference

/-! # Dividing the tail pairing using the opposite frame transition -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (selectedRank)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O b j t e τ σ T M N f : PTm n}
variable {E F F' d m A B R S r s G L K : PTm n}

theorem Frame.congruence (w : Frame n) {x y : Side n}
    (h : Γ ⊢[PRAAx] w.valid y x E F' F j t d M τ) :
    Γ ⊢[PRAAx] integerRect w.quotient d d ⋏
      matEq (identityMat d) (matAdd w.move (scaleMat (natCode M) w.quotient d d) d d) d d := by
  unfold Frame.valid RationalCommonIndex.transition at h
  dsimp only at h
  ipra_rcases h as ⟨_,_,ir,_,_,_,_,cong,_⟩
  exact .andI ir cong

theorem tail_at_rank (x : Side n)
    (h : Γ ⊢[PRAAx] x.lifted P H U V J O b j t e τ T M N f R A r d)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) :
    Γ ⊢[PRAAx] integerRect x.lift d m ⋏
      matEq (matMul R x.lift r d m) (zeroMat r m) r m ⋏
      matEq (matMul A x.lift b d m) x.cut.last b m := by
  have size := rank.eqSymm.eqTrans h.andE₁.andE₁.andE₂.andE₂.andE₁
  ipra_rw [size] using [subst_integerRect,subst_matEq,subst_matMul,subst_zeroMat]
  exact h.andE₂

theorem tail_quotient (x y : Side n) (w : Frame n)
    (hm : Γ ⊢[PRAAx] le one M)
    (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (back : Γ ⊢[PRAAx] w.valid y x E F' F j t d M τ)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m)
    (left : Γ ⊢[PRAAx] x.lifted P H U V J O b j t e τ T M N f R A r d)
    (right : Γ ⊢[PRAAx] y.lifted P H U V J O b j t e σ T M N f S B s d)
    (eq : Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L K d b r s) :
    Γ ⊢[PRAAx] integerMatrix (quotient M (pairingDifference P H U V x.cut.last y.cut.last b m) m) m := by
  have l := x.tail_at_rank left rank
  have h := y.tail_at_rank right rank
  have c := w.congruence back
  exact kernel_quotient hm ig c.andE₁ c.andE₂ l.andE₁ l.andE₂.andE₁ l.andE₂.andE₂
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ eq

#print axioms tail_quotient

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
