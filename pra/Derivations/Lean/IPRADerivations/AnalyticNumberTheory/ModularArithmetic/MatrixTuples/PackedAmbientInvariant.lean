import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientAction

/-! # Both embedded fixed spaces are invariant under the opposite level

A target-fixed matrix embedded by T is invariant under all source
principal matrices. A source-fixed matrix embedded by S is invariant
under their counterparts in the other coordinates. -/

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

theorem ambientAction.sourceInvariant (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y Z) :
    Γ ⊢[PRAAx] PackedRectangle.sourceInvariant H p a m h l d w (matMul T Z l d d) := by
  unfold PackedRectangle.sourceInvariant
  ipra_enter [x] with [hp,c,u,f] using [Fermat.subst_prime,subst_pieceClass,subst_ambientAction,
    subst_fixedAtIdentity,subst_principalLevel,subst_signatureDepth,subst_matEq,subst_matMul,
    subst_deepAction]
  ipra_scope L _ _ shifting [a,h]
  ipra_obtain ⟨iy,eq,g⟩ := fixedAtIdentity.pushed hp c f x
  exact ambientPair.target (ambientAction.atPair u (principalLevel.liftedUnit a' h' hp x) iy eq) g

theorem ambientAction.targetInvariant (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z) :
    Γ ⊢[PRAAx] PackedRectangle.targetInvariant H p a m h z l d w (matMul S Z l d d) := by
  unfold PackedRectangle.targetInvariant
  ipra_enter [v'] with [hp,c,u,f] using [Fermat.subst_prime,subst_pieceClass,subst_ambientAction,
    subst_fixedAtIdentity,subst_principalLevel,subst_signatureDepth,subst_matEq,subst_matMul,
    subst_deepAction,subst_pieceScaled]
  ipra_scope K _ _ shifting [a,h]
  ipra_obtain ⟨ix,g⟩ := fixedAtIdentity.pulled hp c f v'
  have pair := ambientAction.atPair u ix (principalLevel.liftedUnit a' h' hp v') (matEq_refl _ _ _)
  exact ambientPair.source pair g

#print axioms ambientAction.sourceInvariant
#print axioms ambientAction.targetInvariant

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
