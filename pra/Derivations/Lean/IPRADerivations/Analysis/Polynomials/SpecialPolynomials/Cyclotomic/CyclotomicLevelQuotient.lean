import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelWord
import IPRADerivations.Core.GuardedEquivalence
import IPRADerivations.Foundations.FilteredPairedKeys

/-! # Indexing the principal refinement

Two retained rows have the same index precisely when their maximal
labels agree and the transition is principal at level K. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
open RationalDoubleCoset
open RationalProjectedEnergy (gramArray translatedArray)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelKey (Y L mask : PTm 2) :=
  pairKey (shortTag (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L)))
    (levelTag Y L mask)

def keyData (N E C P U D b K x : PTm n) :=
  keyArgs (shortArgs (classArgs E C P U D x) P U b) (levelArgs N E C P U D b K x)
    (pw K (two*phi P*(U*U)))

ipra_subst keyData [subst_keyArgs,subst_shortArgs,subst_classArgs,subst_levelArgs,pw,phi]

def levelCount (Y L mask : PTm 2) (N E C P U D b K x : PTm n) :=
  repCount mask (levelKey Y L mask) N (classArgs E C P U D x) (keyData N E C P U D b K x)

def levelIndex (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :=
  repIndex mask (levelKey Y L mask) N (classArgs E C P U D x) (keyData N E C P U D b K x) i

def levelRow (Y L mask : PTm 2) (N E C P U D b K x r : PTm n) :=
  repRow mask (levelKey Y L mask) N (classArgs E C P U D x) (keyData N E C P U D b K x) r

ipra_subst levelCount [subst_repCount,subst_classArgs,subst_keyData]
ipra_subst levelIndex [subst_repIndex,subst_classArgs,subst_keyData]
ipra_subst levelRow [subst_repRow,subst_classArgs,subst_keyData]

theorem level_count (Y L mask : PTm 2) (N E C P U D b K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (levelCount Y L mask N E C P U D b K x)
      (pw (succ (b+b)) (num 4*phi P*(U*U)) * pw K (two*phi P*(U*U))) :=
  paired_count mask _ _ N _ _ _ _ _
    (short_tag_bounded (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x)) (level_tag_bound Y L mask N E C P U D b K x hk)

variable {Y L mask : PTm 2} {N E a C P U D R b K x i j : PTm n}

theorem level_index_iff (hk : Γ ⊢[PRAAx] le one K)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (s : Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero)) :
    let idx := levelIndex Y L mask N E C P U D b K x
    let base := frameIndex Y L mask N E C P U D b x
    Γ ⊢[PRAAx] Fm.iff (idx i ≐ idx j)
      (base i ≐ base j ⋏ principalLevel Y L U (two*phi P) D K x i j) := by
  let G := gramArray (readRow Y)
  let Z := translatedArray (readRow Y) (patchProgram Y L)
  let z := classArgs E C P U D x
  refine (paired_index_iff mask (shortTag G Z) (levelTag Y L mask) N _ z (shortArgs z P U b)
    _ i j (level_tag_bound Y L mask N E C P U D b K x hk) hi ai hj aj).iffTrans (.iffAndUnder ?_)
  exact level_tag_iff hk.wk o.wk t.wk hf.wk s.wk hi.wk ai.wk hj.wk aj.wk .hyp0

#print axioms level_count
#print axioms level_index_iff

end LeanProofs.IPRA.Analysis.CyclotomicFrame
