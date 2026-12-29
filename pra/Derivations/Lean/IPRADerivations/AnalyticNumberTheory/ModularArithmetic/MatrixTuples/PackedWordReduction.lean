import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLineWord
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.Core.Chain

/-! # Reduction of a nonempty matrix word

If the factors agree after reduction to a divisor, their ordered
products agree after the same reduction. The factor programs may
use different parameters at the two moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m y x k i : PTm n} {A E : PTm 2}

def wordReduction (A E : PTm 2) (Q p m y x k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    changeBase (Syn.shift Q) (Syn.shift p) (Syn.shift m) (Syn.shift m)
      (inst2 A (var 0) (Syn.shift y)) ≐ inst2 E (var 0) (Syn.shift x))

ipra_subst wordReduction [Syn.shift_subst,Syn.subst_shift,subst_changeBase,subst_inst2]

theorem wordReduction_at (red : Γ ⊢[PRAAx] wordReduction A E Q p m y x k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] changeBase Q p m m (inst2 A i y) ≐ inst2 E i x := by
  ipra_elim red at i with [hi] using [wordReduction,subst_changeBase,subst_inst2]

theorem changeBase_word (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] dvd p Q) (red : Γ ⊢[PRAAx] wordReduction A E Q p m y x k) :
    Γ ⊢[PRAAx] changeBase Q p m m (matrixWord A Q m y k) ≐ matrixWord E p m x k := by
  ipra_induct_upto k using [subst_changeBase,subst_matrixWord]
  · exact ipra_chain [changeBase_eq Q p m m (matrixWord_zero A Q m y),
      wordReduction_at red (zero_le k), ← matrixWord_zero E p m x]
  ipra_step [ih,hi] with [hp,hQ,h,red] using [subst_changeBase,subst_matrixWord,subst_wordReduction,dvd]
  exact ipra_chain [changeBase_eq _ _ _ _ (matrixWord_succ A _ _ _ _),
    changeBase_mul _ _ _ _ _ hp hQ h, mul_eq _ _ _ _ (wordReduction_at red hi) ih,
    ← matrixWord_succ E _ _ _ _]

#print axioms wordReduction_at
#print axioms changeBase_word

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
