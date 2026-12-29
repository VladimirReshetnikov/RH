import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchedUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentitySum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyPartners

/-! # Evaluating both indexed sums with tests at the identity

The source and target weights are translated by X and its chosen
partner respectively. Both sums run over all high matrix codes,
with the two tests independent of the chosen representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 28300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra (isEq isEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2}
  {p a m h i r L x j U X : PTm n}

def keyPartner (p a m h z X : PTm n) :=
  localPack p (signatureDepth a m h) m m (piecePush p a m z (keyMatrix p a m h X))

def identityMass (t W : PTm 2) (p a m h z w X : PTm n) :=
  let q := pw p (signatureDepth a m h)
  sum (identityTerms t W) (keyCount p a m h) (identityArgs t p a m h z w X (frameInverse q m m X))

ipra_subst keyPartner [subst_localPack,subst_signatureDepth,subst_piecePush,subst_keyMatrix]
ipra_subst identityMass [subst_sum,subst_keyCount,subst_identityArgs,subst_frameInverse,
  subst_signatureDepth,subst_ap2]

theorem chartHit.identitySums (W : PTm 2) (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m (keyMatrix p a m h X) ≐ j) :
    let z := fstT r
    let Y := keyPartner p a m h z X
    let b := pieceSource p a (signatureDepth a m h) m z (keyMatrix p a m h X)
    Γ ⊢[PRAAx] keySum sourceTag W p a m h z w b ≐ identityMass sourceTag W p a m h z w X ⋏
      keySum targetTag W p a m h z w b ≐ identityMass targetTag W p a m h z w Y := by
  intro z Y b
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have hk := signatureDepth_pos (Γ := Γ) a m h
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  ipra_obtain ⟨hy,eq⟩ := pieceClass.targetPartner (signatureDepth a m h) hp (splitIntegrals.atIndex tab hi)
    c (keyMatrix_integral a m h X hp) (isEq_of_eq code)
  ipra_obtain ⟨bx,by'⟩ := chartHit.matchedUnits (Y := Y) hp hit hx hy code eq
  have left := carriesIndex.sum W hq bx (pieceClass.sourceTranslation w hp c bx by' eq)
  have right := carriesIndex.sum W hq by' (pieceClass.targetTranslation w hp c bx by' eq)
  ipra_rw [sourceTag_at] at left using [subst_keySum]
  ipra_rw [targetTag_at] at right using [subst_keySum]
  have link : Γ ⊢[PRAAx] b ≐ pieceTarget p a (signatureDepth a m h) m z (keyMatrix p a m h Y) := eq
  refine .andI left ?_
  ipra_rw [link] using [subst_keySum]
  exact right

#print axioms chartHit.identitySums

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
