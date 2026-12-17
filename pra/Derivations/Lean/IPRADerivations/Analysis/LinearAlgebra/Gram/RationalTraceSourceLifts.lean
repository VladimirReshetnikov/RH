import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFramePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Lift a common residue from two integral basis changes

Use the first matrix itself as a representative of the common
residue. Both increments are computed from the original matrices.
The source metric is the pullback by the common transport.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLatticeBox (rectKey rectQuotient rectQuotient_integer)
open RationalLiftChainExchange (metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSplitColumn (basisLift restore_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W G A X Y R d M : PTm n}

def FrameLift.atResidue (X R M d : PTm n) : FrameLift n :=
  ⟨X,rectQuotient M X R d d⟩

theorem FrameLift.reduced_at_residue (hm : Γ ⊢[PRAAx] le one M)
    (lift : Γ ⊢[PRAAx] basisLift W G X d) (ir : Γ ⊢[PRAAx] integerMatrix R d)
    (eq : Γ ⊢[PRAAx] rectKey X d d M ≐ rectKey R d d M) :
    Γ ⊢[PRAAx] (atResidue X R M d).reduced R M d := by
  unfold basisLift at lift
  ipra_rcases lift as ⟨nz,ix,inv,_⟩
  exact .andI nz (.andI inv (.andI (rectQuotient_integer M X R d d) (restore_reduction hm ix ir eq)))

structure FrameInputs (n : ℕ) where
  O : PTm n
  E : PTm n
  projection : PTm n
  forward : FrameInput n
  back : FrameInput n

def FrameInputs.pair (s : FrameInputs n) (X Y M d : PTm n) : FramePair n :=
  ⟨s.O,s.E,s.projection,X,.atResidue X X M d,.atResidue Y X M d,s.forward,s.back⟩

def sourceLifts (W A X Y M d : PTm n) :=
  let G := metricGram W A d d
  basisLift G W X d ⋏ basisLift G W Y d ⋏ rectKey X d d M ≐ rectKey Y d d M

theorem FrameInputs.reductions (s : FrameInputs n) (hm : Γ ⊢[PRAAx] le one M)
    (data : Γ ⊢[PRAAx] sourceLifts W A X Y M d) :
    Γ ⊢[PRAAx] (s.pair X Y M d).reductions M d ⋏
      matEq (metricGram W (matMul A X d d d) d d) W d d ⋏
      matEq (metricGram W (matMul A Y d d d) d d) W d d := by
  dsimp only [sourceLifts] at data
  ipra_rcases data as ⟨left,right,eq⟩
  have ix := left.andE₂.andE₁
  have x := FrameLift.reduced_at_residue hm left ix (.eqRefl _)
  have y := FrameLift.reduced_at_residue hm right ix eq.eqSymm
  exact .andI (.andI x y) (.andI
    (matEq_trans (metricGram_right_factor W A X d d d) left.andE₂.andE₂.andE₂)
    (matEq_trans (metricGram_right_factor W A Y d d d) right.andE₂.andE₂.andE₂))

#print axioms FrameLift.reduced_at_residue
#print axioms FrameInputs.reductions

end LeanProofs.IPRA.Analysis.PairedDiscriminants
