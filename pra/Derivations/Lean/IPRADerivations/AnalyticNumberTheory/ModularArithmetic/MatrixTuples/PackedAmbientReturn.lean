import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedImage

/-! # The reverse comparison preserves fixed columns

Every target identity code has a lift paired with a principal
source matrix. Its action on the reverse comparison therefore
reduces to the action of the source identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2270000
set_option maxRecDepth 33200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixFamilies (ambientPair compression_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A H : PTm 2}
  {p a m h z l d y w S C T D X Y s v W R j b V Z : PTm n}
open RationalMatrixFamilies (selectedFixed compression_fixes)

theorem ambientAction.returnAt (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z)
    (by' : let q := pw p (signatureDepth a m h)
      Γ ⊢[PRAAx] basisChange q m Y (frameInverse q m m Y))
    (pair : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceLifts p a k m z (unit (pw p k) m) Y) :
    let E := matMul D S d l d
    Γ ⊢[PRAAx] matEq (matMul (inst2 A Y y) (matMul E Z d d d) d d d) (matMul E Z d d d) d d := by
  dsimp only [pieceLifts,conjugateLifts] at by' pair ⊢
  ipra_obtain ⟨ix,iy,dx,dy,eq⟩ := pair with [hp,u,f,by'] using [Fermat.subst_prime,
    subst_ambientAction,subst_fixedAtIdentity,subst_basisChange,subst_frameInverse,subst_signatureDepth,
    subst_ap2,subst_realizesPair,subst_shearCandidateWidth,subst_shearCandidateB,subst_shearCandidateC,
    subst_shearCandidateD,subst_shearCandidateU,subst_unit,subst_matEq,subst_matMul,subst_inst2]
  ipra_rw [← dy] at by' using [subst_basisChange,subst_frameInverse]
  have left := principalLevel.liftedUnit (Syn.shift a) (Syn.shift h) hp (.andI ix dx)
  have e := ambientPair.backward (ambientAction.atPair u left (.andI iy by') eq)
  dsimp only at e
  ipra_rw [dx,dy] at e using [subst_matEq,subst_matMul,subst_inst2]
  exact compression_fixes e (fixedAtIdentity.atUnit hp f)

theorem ambientAction.carriesBack (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z) :
    Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y
      (matMul (matMul D S d l d) Z d d d) := by
  unfold fixedAtIdentity selectedFixed
  ipra_enter [hx,hit] with [hp,c,u,f] using [Fermat.subst_prime,subst_pieceClass,subst_ambientAction,
    subst_fixedAtIdentity,subst_signatureDepth,subst_keyCount,subst_keyArgs,subst_actionArgs,subst_inst2,
    subst_unit,subst_matEq,subst_matMul,subst_ap2]
  ipra_rw [targetTag_at,targetTag_at] at hit
  have pair := (pieceClass.targetIdentity_iff hp c hx).iffMp hit
  have link := (pieceClass.sameUnitIndex (Syn.shift h) hp c).eqTrans hit.eqSymm
  exact ambientAction.returnAt hp u f (pieceClass.targetUnit hp c hx link) pair

#print axioms ambientAction.returnAt
#print axioms ambientAction.carriesBack

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
