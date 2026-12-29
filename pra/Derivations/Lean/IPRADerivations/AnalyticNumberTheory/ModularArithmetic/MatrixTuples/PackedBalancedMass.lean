import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyFibers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMaskedMass

/-! # Equal filtered masses from unfiltered index balances

Summing over every matrix code on each side gives the same filtered
mass. No multiplicity factor is needed, since balance compares the
sums on the fibres themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalFiberSum (selectedFibers subst_fullFiber masked_total_eq_of_selected)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G W : PTm 2}
  {p a m h d y z S T j w L x i r : PTm n}

theorem balancedKeys.sourceFibers (G : PTm 2) (L x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w) :
    let N := keyCount p a m h
    let v := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] selectedFibers sourceTag (sourceMask G) (rawWeight W) targetTag (targetMask G) (rawWeight W) N v N v := by
  dsimp only
  unfold selectedFibers
  ipra_enter [hi] with [hp,hf,c,bal] using [Fermat.subst_prime,subst_coefficientsIntegral,subst_pieceClass,
    subst_balancedKeys,subst_keyCount,subst_keyArgs,subst_inst2,subst_fullFiber]
  ipra_scope i _ _ shifting [p,a,m,h,z,j,L,x,w]
  ipra_cases (sourceMask_cases G p' a' m' h' z' j' L' x' w' i) as [off,on] with [hp,hf,c,bal,hi]
  · exact .orI₁ off
  exact .orI₂ (balancedKeys.sourceFull hp hf c bal hi on)

theorem balancedKeys.targetFibers (G : PTm 2) (L x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w) :
    let N := keyCount p a m h
    let v := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] selectedFibers targetTag (targetMask G) (rawWeight W) sourceTag (sourceMask G) (rawWeight W) N v N v := by
  dsimp only
  unfold selectedFibers
  ipra_enter [hi] with [hp,c,bal] using [Fermat.subst_prime,subst_pieceClass,
    subst_balancedKeys,subst_keyCount,subst_keyArgs,subst_inst2,subst_fullFiber]
  ipra_scope i _ _ shifting [p,a,m,h,z,j,L,x,w]
  ipra_cases (targetMask_cases G p' a' m' h' z' j' L' x' w' i) as [off,on] with [hp,c,bal,hi]
  · exact .orI₁ off
  exact .orI₂ (balancedKeys.targetFull hp c bal hi on)

theorem balancedKeys.mass (G : PTm 2) (L u R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z S T j)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w) :
    let N := keyCount p a m h
    let r := listedLiftArgs p a m h
    let v := listedArgs L (readingContext p a m h u R x) w
    Γ ⊢[PRAAx] cellMass deepLifts (listedWeights G W) p a m z N r v j ≐
      standardMass deepLifts (listedWeights G W) p a m N r v j := by
  let N := keyCount p a m h
  let t := readingContext p a m h u R x
  have eq := masked_total_eq_of_selected (sourceTag_covers a m h z j L t w hp)
    (targetTag_covers a m h z j L t w hp) (balancedKeys.sourceFibers G L t hp hf c bal)
    (balancedKeys.targetFibers G L t hp c bal)
  exact ipra_chain [cellMass.masked G W p a m h z j L u R x w N,← eq,
    ← standardMass.masked G W p a m h z j L u R x w N]

#print axioms balancedKeys.sourceFibers
#print axioms balancedKeys.targetFibers
#print axioms balancedKeys.mass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
