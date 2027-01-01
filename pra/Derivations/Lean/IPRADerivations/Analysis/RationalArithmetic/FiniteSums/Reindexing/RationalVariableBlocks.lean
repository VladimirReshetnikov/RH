import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.VariableBlocks

/-! # Rational sums over consecutive blocks

The total of the block sums agrees with the rational sum on the
concatenation. The sizes, block sums and terms may use different
parameters. Empty blocks need no special treatment. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis.RationalVariableBlocks

open_ipra
open LeanProofs.IPRA.Foundations.VariableBlocks (start subst_start)
open RationalAlgebra (add_congr)
open RationalFiniteSum (sum subst_sum)
open RationalSumSegments (sum_congr split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (len f g : PTm 2) (K x y z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ inst2 f (var 0) (Syn.shift y) ≐
    sum (offB g) (inst2 len (var 0) (Syn.shift x))
      (pairT (start len (var 0) (Syn.shift x)) (Syn.shift z)))

ipra_subst rows [Syn.subst_shift,Syn.shift_subst]

private theorem step (len f g : PTm 2) (j x y z : PTm n)
    (ih : Γ ⊢[PRAAx] sum f j y ≐ sum g (start len j x) z)
    (h : Γ ⊢[PRAAx] inst2 f j y ≐
      sum (offB g) (inst2 len j x) (pairT (start len j x) z)) :
    Γ ⊢[PRAAx] sum f (succ j) y ≐ sum g (start len (succ j) x) z := by
  have e := (sum_congr (Γ := Γ) g (sum_succ' len j x) (.eqRefl z)).eqTrans
    (split g (start len j x) (inst2 len j x) z)
  exact (RationalFiniteSum.sum_succ f j y).eqTrans ((add_congr ih h).eqTrans e.eqSymm)

theorem flatten (len f g : PTm 2) (K x y z : PTm n) (h : Γ ⊢[PRAAx] rows len f g K x y z) :
    Γ ⊢[PRAAx] sum f K y ≐ sum g (start len K x) z := by
  ipra_induct_upto K using [subst_sum,subst_start]
  · exact (RationalFiniteSum.sum_zero f y).eqTrans
      ((sum_congr g (sum_zero len x) (.eqRefl z)).eqTrans (RationalFiniteSum.sum_zero g z)).eqSymm
  · exact step len f g (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift z) Prf.hyp1 h.atBoundedStep

theorem uniform (f g : PTm 2) (K B y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      inst2 f (var 0) (Syn.shift y) ≐
        sum (offB g) (Syn.shift B) (pairT (var 0 * Syn.shift B) (Syn.shift z)))) :
    Γ ⊢[PRAAx] sum f K y ≐ sum g (K*B) z := by
  refine (flatten (var 1) f g K B y z ?_).eqTrans (sum_congr g (sum_const_param K B) (.eqRefl _))
  unfold rows
  ipra_enter [hj] using [subst_start,subst_sum]
  refine (h.allOpen.wk.impE hj).eqTrans (sum_congr _ ?_ (congrPairT (sum_const_param _ _).eqSymm (.eqRefl _)))
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms subst_rows
#print axioms flatten
#print axioms uniform

end LeanProofs.IPRA.Analysis.RationalVariableBlocks
