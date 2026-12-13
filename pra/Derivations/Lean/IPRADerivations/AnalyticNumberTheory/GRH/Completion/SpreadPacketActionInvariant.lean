import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionShare

/-! Commutation with a class permutation follows from simultaneous invariance of the two matrix indices. This applies to the exact selector compiled from a packet program. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion image)
open SpreadMatrixTrace (same pre read)
open SpreadGreedyStack (target subst_target)
open SpreadInducedAction (stable commutes subst_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def invariantRow (r : PTm 2) (P M z i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    cell (Syn.shift P) (inst2 r (Syn.shift i) (Syn.shift z))
      (inst2 r (var 0) (Syn.shift z)) ≐ cell (Syn.shift P) (Syn.shift i) (var 0))
ipra_subst invariantRow [Syn.subst_shift,Syn.shift_subst]

def invariant (r : PTm 2) (P M z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ invariantRow r (Syn.shift P) (Syn.shift M) (Syn.shift z) (var 0))
ipra_subst invariant [Syn.subst_shift,Syn.shift_subst]

theorem invariant_at (r : PTm 2) (P M z i j : PTm n)
    (w : Γ ⊢[PRAAx] invariant r P M z)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell P (inst2 r i z) (inst2 r j z) ≐ cell P i j := by
  ipra_specialize w at i as t with [hi] using [invariant,subst_invariantRow]
  ipra_elim t at j with [hj] using [invariantRow,subst_cell,subst_inst2]

theorem commute_at (r s : PTm 2) (P M z i j : PTm n)
    (a : Γ ⊢[PRAAx] inclusion r s M M z) (b : Γ ⊢[PRAAx] inclusion s r M M z)
    (w : Γ ⊢[PRAAx] invariant r P M z)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap (select r M M z) P M M M) i j ≐
      cell (rightMap P (select r M M z) M M M) i j := by
  have u := image _ _ _ _ _ _ a hi
  have v := image _ _ _ _ _ _ b hj
  have k := invariant_at _ _ _ _ _ _ w hi v.andE₁
  ipra_rw [v.andE₂] at k using [subst_cell]
  exact (select_at r _ _ _ _ _ _ _ hi hj u.andE₁).eqTrans ((recode_congr k).eqTrans
    ((right_at s _ _ _ _ _ _ hi hj v.andE₁).eqSymm.eqTrans
      (SpreadMatrixTrace.read (pre P M (transpose r s M z a b)) hi hj)))

theorem commute (r s : PTm 2) (P M z : PTm n)
    (a : Γ ⊢[PRAAx] inclusion r s M M z) (b : Γ ⊢[PRAAx] inclusion s r M M z)
    (w : Γ ⊢[PRAAx] invariant r P M z) :
    Γ ⊢[PRAAx] commutes (select r M M z) P M := by
  unfold commutes same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [a,b,w] using [subst_select,subst_rightMap,subst_cell,
    subst_inclusion,subst_invariant]
  exact commute_at _ _ _ _ _ _ _ a b w hi hj

def fixed (r : PTm 2) (P G K C y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶ invariant (lift r) (Syn.shift P) (Syn.shift K*Syn.shift C)
    (pairT (Syn.shift K) (pairT (var 0) (Syn.shift y))))
ipra_subst fixed [Syn.subst_shift,Syn.shift_subst]

theorem stable_of_fixed (r p q : PTm 2) (θ : PTm 1) (P G K C y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] laws r p q G C y)
    (w : Γ ⊢[PRAAx] fixed r P G K C y) :
    Γ ⊢[PRAAx] stable (operator r θ) P G (K*C) y := by
  unfold stable
  ipra_enter [hg] with [key,size,hk,a] using [subst_block,subst_target,subst_laws,subst_commutes]
  ipra_rw [operator_at r θ _ _ _ _ key size] using [subst_commutes]
  exact commute _ _ _ _ _ (lift_inverse _ _ _ _ _ hk (left _ _ _ _ _ _ _ a hg))
    (lift_inverse _ _ _ _ _ hk (right _ _ _ _ _ _ _ a hg)) (w.allOpen.wk.impE hg)

#print axioms invariant_at
#print axioms commute_at
#print axioms commute
#print axioms stable_of_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
