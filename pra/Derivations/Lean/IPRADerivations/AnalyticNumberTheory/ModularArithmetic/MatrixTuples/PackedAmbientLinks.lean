import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftEquivariance

/-! # Intertwining by projection from the second copy

The same calculation applies to a lifted unit pair and to a single
ambient test acting on the two level spaces. It gives an identity
on the whole level space before restriction to fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixFamilies (ambientPair compression_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A H : PTm 2}
  {p a m h z l d y w S C T D X Y s v W R j b V Z : PTm n}

theorem linksFixed.of_intertwining {P Q E : PTm n} (A : PTm 2) (p a m h z b V y : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matMul P E d d d) (matMul E Q d d d) d d) :
    Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E P Q := by
  unfold linksFixed
  ipra_enter [_f] with [e] using [subst_fixedAtIdentity,subst_matEq,subst_matMul]
  ipra_mat_mul [e]

theorem ambientAction.links (b V : PTm n)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D) :
    Γ ⊢[PRAAx] linksLifts A p a m h z b V d y (matMul C T d l d) := by
  unfold linksLifts liftLinkRow
  ipra_enter [ix,bx,iy,by',eq] with [u] using [subst_ambientAction,subst_integralRect,
    subst_basisChange,subst_frameInverse,subst_signatureDepth,subst_ap2,subst_localPack,
    subst_matEq,subst_pieceScaled,subst_linksFixed,subst_inst2,subst_matMul]
  have act := ambientAction.atPair u (.andI ix bx) (.andI iy by') eq
  exact linksFixed.of_intertwining _ _ _ _ _ _ _ _ _ (ambientPair.forward act)

theorem ambientAction.test (A : PTm 2) (p a m h z b y : PTm n)
    (g : Γ ⊢[PRAAx] ambientPair d l S C T D W V V) :
    Γ ⊢[PRAAx] linksFixed A p a m h z b V d y (matMul C T d l d) V V :=
  linksFixed.of_intertwining _ _ _ _ _ _ _ _ _ (ambientPair.forward g)

#print axioms linksFixed.of_intertwining
#print axioms ambientAction.links
#print axioms ambientAction.test

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
