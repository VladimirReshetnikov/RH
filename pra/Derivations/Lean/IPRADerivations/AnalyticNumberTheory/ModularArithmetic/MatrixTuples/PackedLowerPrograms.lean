import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerLinear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUpper

/-! # Programs for the lower component and its translate

Both use the same parameter as the two upper outputs. The first
program enumerates combinations of the first j generators, and the
second adds the generator at index j. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mapData (p m d t S B w z : PTm n) := upperArgs p m d S B (pairT t (pairT w z))

def translatedLower (U T : PTm 2) (p m d t j i w z : PTm n) :=
  add p t d (lower U T p m d t j i w z) (inst2 U j w)

ipra_subst mapData [subst_upperArgs]
ipra_subst translatedLower [subst_add,subst_lower,subst_inst2]

def lowerMap (U T : PTm 2) : PTm 2 :=
  let a := fstT (fstT (sndT (var 1)))
  let b := sndT (sndT (var 1))
  lower U T (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (fstT (var 1)) (var 0) (fstT (sndT b)) (sndT (sndT b))

def nextMap (U T : PTm 2) : PTm 2 :=
  let a := fstT (fstT (sndT (var 1)))
  let b := sndT (sndT (var 1))
  translatedLower U T (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT b)
    (fstT (var 1)) (var 0) (fstT (sndT b)) (sndT (sndT b))

theorem lowerMap_at (U T : PTm 2) (p m d t S B w z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowerMap U T) i (pairT j (mapData p m d t S B w z)) ≐
      lower U T p m d t j i w z := by
  unfold mapData upperArgs shape
  ipra_eval [lowerMap,subst_lower]

theorem nextMap_at (U T : PTm 2) (p m d t S B w z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (nextMap U T) i (pairT j (mapData p m d t S B w z)) ≐
      add p t d (lower U T p m d t j i w z) (inst2 U j w) := by
  unfold mapData upperArgs shape
  ipra_eval [nextMap,subst_translatedLower]

theorem nextMap_offset (U T : PTm 2) (p m d t S B w z j : PTm n) :
    Γ ⊢[PRAAx] offset (lowerMap U T) (nextMap U T) p m d t j (mapData p m d t S B w z) (inst2 U j w) := by
  unfold offset
  ipra_enter [_hi] using [subst_candidates,subst_mapData,subst_add,subst_inst2]
  exact (nextMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (add_eq _ _ _ (lowerMap_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms lowerMap_at
#print axioms nextMap_offset

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
