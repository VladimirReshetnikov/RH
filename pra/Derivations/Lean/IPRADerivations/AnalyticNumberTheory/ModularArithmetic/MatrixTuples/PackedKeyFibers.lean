import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyBalance
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyPartners

/-! # Passing from an individual lift to its whole fibre

Every retained source or target code has an opposite partner. The
masks agree across every pair with equal indices. Consequently one
balance equation at a source index applies to the whole fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (fullFiber matchingMasks)
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G W : PTm 2}
  {p a m h d y z S T j w L x i r : PTm n}

private theorem pairedFull
    (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w)
    (hi : Γ ⊢[PRAAx] lt i (keyCount p a m h)) (hr : Γ ⊢[PRAAx] lt r (keyCount p a m h))
    (e : Γ ⊢[PRAAx] inst2 sourceTag i (keyArgs p a m h z j L x w) ≐
      inst2 targetTag r (keyArgs p a m h z j L x w))
    (hit : Γ ⊢[PRAAx] inst2 (sourceMask G) i (keyArgs p a m h z j L x w) ≐ one) :
    let N := keyCount p a m h
    let v := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] fullFiber sourceTag (sourceMask G) (rawWeight W) targetTag (targetMask G) (rawWeight W)
      N v N v (inst2 sourceTag i v) :=
  matchingMasks.full (pieceClass.masks_agree G h L x w hp c) hi hr e hit
    (balancedKeys.atIndex L x bal hi (sourceMask.cell hit))

theorem balancedKeys.sourceFull (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w)
    (hi : Γ ⊢[PRAAx] lt i (keyCount p a m h))
    (hit : Γ ⊢[PRAAx] inst2 (sourceMask G) i (keyArgs p a m h z j L x w) ≐ one) :
    let N := keyCount p a m h
    let v := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] fullFiber sourceTag (sourceMask G) (rawWeight W) targetTag (targetMask G) (rawWeight W)
      N v N v (inst2 sourceTag i v) := by
  let k := signatureDepth a m h
  let q := localPack p k m m (piecePush p a m z (keyMatrix p a m h i))
  ipra_obtain ⟨hq,link⟩ := pieceClass.targetPartner k hp hf c (keyMatrix_integral a m h i hp) (sourceMask.cell hit)
  have e := ipra_chain [sourceTag_at p a m h z j L x w i,link,← targetTag_at p a m h z j L x w q]
  exact pairedFull hp c bal hi hq e hit

theorem balancedKeys.targetFull (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w)
    (hi : Γ ⊢[PRAAx] lt i (keyCount p a m h))
    (hit : Γ ⊢[PRAAx] inst2 (targetMask G) i (keyArgs p a m h z j L x w) ≐ one) :
    let N := keyCount p a m h
    let v := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] fullFiber targetTag (targetMask G) (rawWeight W) sourceTag (sourceMask G) (rawWeight W)
      N v N v (inst2 targetTag i v) := by
  let k := signatureDepth a m h
  let q := localPack p k m m (pieceScaled p a m z (keyMatrix p a m h i))
  ipra_obtain ⟨hq,link⟩ := pieceClass.sourcePartner k hp c (keyMatrix_integral a m h i hp) (targetMask.cell hit)
  have e := ipra_chain [sourceTag_at p a m h z j L x w q,link,← targetTag_at p a m h z j L x w i]
  have test := matchingMasks.atIndex (pieceClass.masks_agree G h L x w hp c) hq hi e
  exact fullFiber.swap (pairedFull hp c bal hq hi e (test.eqTrans hit)) e

#print axioms balancedKeys.sourceFull
#print axioms balancedKeys.targetFull

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
