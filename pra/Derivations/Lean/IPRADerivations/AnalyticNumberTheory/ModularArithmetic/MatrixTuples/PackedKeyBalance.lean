import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeySum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMasks

/-! # The local balance condition on raw weights

At the index of each source lift in cell j, ask for equality of the
two unfiltered sums. This condition is independent of the signature
list and of the choice of tests on that list. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (left_of_band)
open RationalFiberSum (grouped)
open RationalMatrixAlgebra (isEq subst_isEq isEq_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W G : PTm 2} {p a m h z j w L x i : PTm n}

def balancedKeys (W : PTm 2) (p a m h z j w : PTm n) :=
  let P := Syn.shift p
  let A := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let X := keyMatrix P A M H (var 0)
  let k := pieceSource P A (signatureDepth A M H) M (Syn.shift z) X
  Fm.all (lt (var 0) (keyCount P A M H) ⟶
    isEq (localPack P (A+pieceDepth A) M M X) (Syn.shift j) ≐ one ⟶
    keySum sourceTag W P A M H (Syn.shift z) (Syn.shift w) k ≐
    keySum targetTag W P A M H (Syn.shift z) (Syn.shift w) k)

ipra_subst balancedKeys [Syn.shift_subst,Syn.subst_shift,subst_keyMatrix,subst_pieceSource,
  subst_signatureDepth,subst_keyCount,subst_isEq,subst_localPack,subst_pieceDepth,subst_keySum,subst_ap2]

theorem sourceMask.cell
    (hit : Γ ⊢[PRAAx] inst2 (sourceMask G) i (keyArgs p a m h z j L x w) ≐ one) :
    Γ ⊢[PRAAx] isEq (localPack p (a+pieceDepth a) m m (keyMatrix p a m h i)) j ≐ one :=
  left_of_band (isEq_cases _ _) ((sourceMask_at G _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans hit)

theorem targetMask.cell
    (hit : Γ ⊢[PRAAx] inst2 (targetMask G) i (keyArgs p a m h z j L x w) ≐ one) :
    Γ ⊢[PRAAx] cellSelection p a m z j (keyMatrix p a m h i) ≐ one :=
  left_of_band (cellSelection_cases _ _ _ _ _ _) ((targetMask_at G _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans hit)

theorem balancedKeys.atIndex (L x : PTm n)
    (bal : Γ ⊢[PRAAx] balancedKeys W p a m h z j w)
    (hi : Γ ⊢[PRAAx] lt i (keyCount p a m h))
    (hit : Γ ⊢[PRAAx] isEq (localPack p (a+pieceDepth a) m m (keyMatrix p a m h i)) j ≐ one) :
    let r := keyArgs p a m h z j L x w
    let b := inst2 sourceTag i r
    let q := pairT (keyCount p a m h) r
    Γ ⊢[PRAAx] inst2 (grouped sourceTag (rawWeight W)) b q ≐
      inst2 (grouped targetTag (rawWeight W)) b q := by
  dsimp only
  refine (sourceTag_sum _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (targetTag_sum _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [sourceTag_at] using [subst_keySum]
  ipra_elim bal at i with [hi,hit] using [balancedKeys,subst_keyMatrix,subst_pieceSource,subst_signatureDepth,
    subst_keyCount,subst_isEq,subst_localPack,subst_pieceDepth,subst_keySum,subst_ap2]

#print axioms sourceMask.cell
#print axioms targetMask.cell
#print axioms balancedKeys.atIndex

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
