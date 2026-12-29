import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientInvariant

/-! # Inverse comparison maps from two splittings

Suppose S and T embed the level in the common space with left
inverses C and D. If the two projections recover columns invariant
under the respective principal actions, CT and DS are inverse on
the two fixed spaces. -/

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

def levelSplittings (H : PTm 2) (p a m h z l d w S C T D : PTm n) :=
  matEq (matMul C S d l d) (identityMat d) d d ⋏
  matEq (matMul D T d l d) (identityMat d) d d ⋏
  sourceRange H p a m h l d w S C ⋏ targetRange H p a m h z l d w T D

ipra_subst levelSplittings [subst_matEq,subst_matMul,subst_identityMat,subst_sourceRange,subst_targetRange]

theorem levelSplittings.recoverTarget (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (g : Γ ⊢[PRAAx] levelSplittings H p a m h z l d w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y Z) :
    Γ ⊢[PRAAx] matEq (matMul (matMul D S d l d) (matMul (matMul C T d l d) Z d d d) d d d) Z d d :=
  compression_inverse g.andE₂.andE₁
    (sourceRange.atMatrix g.andE₂.andE₂.andE₁ (ambientAction.sourceInvariant hp c u f))

theorem levelSplittings.recoverSource (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W R j)
    (u : Γ ⊢[PRAAx] ambientAction A H p a m h z l d y w S C T D)
    (g : Γ ⊢[PRAAx] levelSplittings H p a m h z l d w S C T D)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z) :
    Γ ⊢[PRAAx] matEq (matMul (matMul C T d l d) (matMul (matMul D S d l d) Z d d d) d d d) Z d d :=
  compression_inverse g.andE₁
    (targetRange.atMatrix g.andE₂.andE₂.andE₂ (ambientAction.targetInvariant hp c u f))

#print axioms levelSplittings.recoverTarget
#print axioms levelSplittings.recoverSource

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
