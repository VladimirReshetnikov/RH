import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCommonFibers

/-! # Retaining both fibers at a matched tag

Cross-list agreement of masks suffices at any tag with a witness on
each side. One retained witness forces both fibers to be retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t A V u B W : PTm 2} {N x M y i j k l : PTm n}

def matchingMaskRow (u B : PTm 2) (M y k b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (Syn.shift k ≐ inst2 u (var 0) (Syn.shift y)) ⟶
    Syn.shift b ≐ inst2 B (var 0) (Syn.shift y))

ipra_subst matchingMaskRow [Syn.subst_shift,Syn.shift_subst,subst_inst2]

def matchingMasks (t A u B : PTm 2) (N x M y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ matchingMaskRow u B (Syn.shift M) (Syn.shift y)
    (inst2 t (var 0) (Syn.shift x)) (inst2 A (var 0) (Syn.shift x)))

ipra_subst matchingMasks [Syn.subst_shift,Syn.shift_subst,subst_matchingMaskRow,subst_inst2]

theorem matchingMasks.atIndex (h : Γ ⊢[PRAAx] matchingMasks t A u B N x M y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j M)
    (hit : Γ ⊢[PRAAx] inst2 t i x ≐ inst2 u j y) :
    Γ ⊢[PRAAx] inst2 A i x ≐ inst2 B j y := by
  ipra_elim h at i with [hi] using [matchingMasks,subst_matchingMaskRow,subst_inst2]
    at j with [hj,hit] using [matchingMaskRow,subst_inst2]

theorem matchingMasks.full (h : Γ ⊢[PRAAx] matchingMasks t A u B N x M y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j M)
    (hit : Γ ⊢[PRAAx] inst2 t i x ≐ inst2 u j y)
    (keep : Γ ⊢[PRAAx] inst2 A i x ≐ one)
    (raw : Γ ⊢[PRAAx] inst2 (grouped t V) (inst2 t i x) (pairT N x) ≐
      inst2 (grouped u W) (inst2 t i x) (pairT M y)) :
    Γ ⊢[PRAAx] fullFiber t A V u B W N x M y (inst2 t i x) := by
  refine .andI ?_ (.andI ?_ raw)
  · have onRight := (matchingMasks.atIndex h hi hj hit).eqSymm.eqTrans keep
    unfold fiberMask
    ipra_enter [ha,tag] with [h,hj,hit,onRight] using [subst_matchingMasks,subst_inst2]
    exact (matchingMasks.atIndex h ha hj (tag.eqTrans hit)).eqTrans onRight
  · unfold fiberMask
    ipra_enter [hb,tag] with [h,hi,keep] using [subst_matchingMasks,subst_inst2]
    exact (matchingMasks.atIndex h hi hb tag.eqSymm).eqSymm.eqTrans keep

theorem fullFiber.swap (full : Γ ⊢[PRAAx] fullFiber t A V u B W N x M y k)
    (tag : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] fullFiber u B W t A V M y N x l := by
  ipra_rw [← tag] using [subst_fullFiber]
  exact .andI full.andE₂.andE₁ (.andI full.andE₁ full.andE₂.andE₂.eqSymm)

#print axioms matchingMasks.atIndex
#print axioms matchingMasks.full
#print axioms fullFiber.swap

end LeanProofs.IPRA.Analysis.RationalFiberSum
