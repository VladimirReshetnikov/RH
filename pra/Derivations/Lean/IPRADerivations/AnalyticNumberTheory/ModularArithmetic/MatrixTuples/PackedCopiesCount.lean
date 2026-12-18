import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowKeyInverse

/-! # The exact intertwiner count for any number of companion blocks

Reading one first row per block is a bijection with words of length r
in radix p^d. The empty stack is included. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (retractsVia rank_eq_via keepsAll rank_of_all)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d B z : PTm n} {T : PTm 2}

def readKeys : PTm 2 :=
  rowKeys (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

def writeKeys (T : PTm 2) : PTm 2 :=
  fromKeys T (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

theorem readKeys_at (p d r A : PTm n) :
    Γ ⊢[PRAAx] inst2 readKeys A (pairT (pairT p d) r) ≐ rowKeys p d r A := by
  ipra_eval [readKeys,subst_rowKeys]

theorem writeKeys_at (T : PTm 2) (p d r i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (writeKeys T) i (pairT (pairT p d) (pairT r z)) ≐ fromKeys T p d r i z := by
  ipra_eval [writeKeys,subst_fromKeys]

private theorem key_kept (i : PTm n) : Γ ⊢[PRAAx] neg (inst2 one i zero ≐ zero) := by
  have e : inst2 one i zero = (one : PTm n) := by simp [inst2,one]
  rw [e]
  exact .impI (one_ne_zero _ .hyp0)

private theorem keys_retract_at {r A : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (ha : Γ ⊢[PRAAx] lt A (size p (d*r) d))
    (hc : Γ ⊢[PRAAx] blockCommutes p d r B A) :
    let i := inst2 readKeys A (pairT (pairT p d) r)
    Γ ⊢[PRAAx] lt i (pw (pw p d) r) ⋏ neg (inst2 one i zero ≐ zero) ⋏
      inst2 (writeKeys T) i (pairT (pairT p d) (pairT r z)) ≐ A := by
  have e := readKeys_at (Γ := Γ) p d r A
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (rowKeys_lt _ _ _ hp)) (.andI (key_kept _) ?_)
  exact (congrInst2 _ e (.eqRefl _)).eqTrans
    ((writeKeys_at _ _ _ _ _ _).eqTrans (fromKeys_rowKeys hp hd h ha hc))

private theorem keys_enumerate_at {r i : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) (hi : Γ ⊢[PRAAx] lt i (pw (pw p d) r)) :
    let A := inst2 (writeKeys T) i (pairT (pairT p d) (pairT r z))
    Γ ⊢[PRAAx] lt A (size p (d*r) d) ⋏
      neg (inst2 homTest A (homData p (d*r) d (copies p d r B) B) ≐ zero) ⋏
      inst2 readKeys A (pairT (pairT p d) r) ≐ i := by
  have e := writeKeys_at (Γ := Γ) T p d r i z
  have ok := homTest_of_blocks hp hd (fromKeys_commutes r i hp hd h)
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (fromKeys_lt _ _ _ _ _ hp))
    (.andI (.impI (ok.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0))) ?_)
  exact (congrInst2 _ e (.eqRefl _)).eqTrans
    ((readKeys_at _ _ _ _).eqTrans (rowKeys_fromKeys hp hd h hi))

theorem keys_retract (r : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] retractsVia homTest one readKeys (writeKeys T) (size p (d*r) d)
      (pw (pw p d) r) (homData p (d*r) d (copies p d r B) B) zero
      (pairT (pairT p d) r) (pairT (pairT p d) (pairT r z)) := by
  unfold retractsVia
  ipra_enter [ha,ok] with [hp,hd,h] using [subst_rowChart,subst_size,subst_homData,subst_copies]
  exact keys_retract_at hp hd h ha (blocks_of_homTest hp hd ok)

theorem keys_enumerate (r : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] retractsVia one homTest (writeKeys T) readKeys (pw (pw p d) r)
      (size p (d*r) d) zero (homData p (d*r) d (copies p d r B) B)
      (pairT (pairT p d) (pairT r z)) (pairT (pairT p d) r) := by
  unfold retractsVia
  ipra_enter [hi,_ok] with [hp,hd,h] using [subst_rowChart,subst_size,subst_homData,subst_copies]
  exact keys_enumerate_at hp hd h hi

theorem copies_count (r : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rowChart T p d B z) :
    Γ ⊢[PRAAx] homCount p (d*r) d (copies p d r B) B ≐ pw (pw p d) r := by
  have all : Γ ⊢[PRAAx] keepsAll one (pw (pw p d) r) zero := by
    unfold keepsAll
    ipra_enter [_hi]
    exact key_kept _
  exact (homCount_rank _ _ _ _ _).eqTrans ((rank_eq_via (keys_retract r hp hd h)
    (keys_enumerate r hp hd h)).eqTrans (rank_of_all all (le_refl _)))

#print axioms copies_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
