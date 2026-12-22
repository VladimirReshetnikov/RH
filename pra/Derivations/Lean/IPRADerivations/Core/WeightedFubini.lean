import IPRADerivations.Core.Fubini
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas

/-!
# Finite sums with a weight and parameter for each row

For each row `p`, evaluate the inner sum with parameter `data(p,y)`
and multiply it by the row weight `w(p,y)`. The same total can be
computed by summing columns first.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.WeightedFubini

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (f data w : PTm 2) : PTm 3 :=
  inst2 f (var 1) (inst2 data (var 0) (var 2))*inst2 w (var 0) (var 2)

theorem entry (f data w : PTm 2) (p j y : PTm n) :
    inst3 (matrix f data w) p j y = inst2 f j (inst2 data p y)*inst2 w p y := by
  simp only [matrix,inst3,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem row_sum (f data w : PTm 2) (p Q y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (matrix f data w)) p (pairT Q y) ≐
      inst2 w p y*ap2 (sumF f) Q (inst2 data p y) := by
  refine (oB_at (matrix f data w) p Q y).eqTrans ?_
  refine sum_scale_bounded (rowB (matrix f data w)) f Q (inst2 w p y) (inst2 data p y) (pairT p y) ?_
  ipra_enter [_inside]
  rw [inst2_rowB,entry]
  refine (mul_comm _ _).eqTrans ?_
  exact congrMul (congrInst2 w (fst_pair _ _) (snd_pair _ _))
    (congrInst2 f (.eqRefl _) (congrInst2 data (fst_pair _ _) (snd_pair _ _)))

/-- Read the weighted sum in column order. -/
def columnFirst (f data w : PTm 2) (N Q y : PTm n) :=
  ap2 (sumF (pB (matrix f data w))) Q (pairT N y)

theorem exchange (f data w : PTm 2) (N Q y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (matrix f data w))) N (pairT Q y) ≐ columnFirst f data w N Q y :=
  fubini (matrix f data w) N Q y

#print axioms row_sum
#print axioms exchange

end LeanProofs.IPRA.WeightedFubini

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeGainTranspose
export LeanProofs.IPRA.WeightedFubini
  (matrix entry row_sum exchange)
open_ipra

abbrev placeFirst {n : ℕ} (f data w : PTm 2) (N Q y : PTm n) :=
  WeightedFubini.columnFirst f data w N Q y
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeGainTranspose
