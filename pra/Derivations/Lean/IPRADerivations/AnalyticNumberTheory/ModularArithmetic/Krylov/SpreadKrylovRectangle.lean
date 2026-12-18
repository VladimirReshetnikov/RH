import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovUnique
import IPRADerivations.Foundations.GuardedTotalization

/-! Flatten a rectangular table of residues in row order.
The width may be zero, since recovering a cell requires a
column strictly below that width. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cut (i j a b : PTm n) := sel (eqb (monus j i) zero) b a

ipra_subst cut [sel]

theorem cut_before {i j : PTm n} (a b : PTm n)
    (h : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] cut i j a b ≐ a :=
  sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt (Common.one_le_monus_of_lt i j h))))

theorem cut_after {i j : PTm n} (a b : PTm n)
    (h : Γ ⊢[PRAAx] le j i) : Γ ⊢[PRAAx] cut i j a b ≐ b := sel_one (eqb_of_eq h)

def flat (f : PTm 3) : PTm 2 :=
  let W := fstT (var 1)
  inst3 f (quo (var 0) W) (rem (var 0) W) (sndT (var 1))

def rectangle (f : PTm 3) (p H W z : PTm n) := word (flat f) p (H*W) (pairT W z)

ipra_subst rectangle

theorem flat_at (f : PTm 3) (i j W z : PTm n) (hj : Γ ⊢[PRAAx] lt j W) :
    Γ ⊢[PRAAx] inst2 (flat f) (i*W+j) (pairT W z) ≐ inst3 f i j z := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have h := div_mod_unique_at pos (congrAdd (mul_comm i W) (.eqRefl _)) hj
  ipra_eval [flat,subst_inst3]
  exact congrInst3 _ ((congrAp2 quoF (.eqRefl _) (fst_pair _ _)).eqTrans h.andE₁)
    ((congrAp2 remF (.eqRefl _) (fst_pair _ _)).eqTrans h.andE₂) (snd_pair _ _)

theorem cell_at (f : PTm 3) (p H W x y i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i H) (hj : Γ ⊢[PRAAx] lt j W)
    (e : Γ ⊢[PRAAx] rectangle f p H W x ≐ rectangle f p H W y) :
    Γ ⊢[PRAAx] rem (inst3 f i j x) p ≐ rem (inst3 f i j y) p := by
  have a := read_mod _ _ _ _ _ _ (same_word _ _ _ _ _ hp e) (Order.mul_add_lt_mul hi hj)
  exact (congrAp2 remF (flat_at _ _ _ _ _ hj).eqSymm (.eqRefl _)).eqTrans
    (a.eqTrans (congrAp2 remF (flat_at _ _ _ _ _ hj) (.eqRefl _)))

#print axioms cell_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
