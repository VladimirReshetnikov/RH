import IPRADerivations.Core.Descent
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.ProdLemmas

/-! # Products with a single change of value

The cutoff and both values may depend on a common parameter.
The two blocks can be empty, including simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Foundations.TwoBlock

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {i f y : PTm n}
variable (u a b : PTm 1)

def row : PTm 2 :=
  let r := eqb (monus (inst1 u (var 1)) (var 0)) zero
  monus one r * inst1 a (var 1) + r * inst1 b (var 1)

private theorem entry (i y : PTm n) :
    let r := eqb (monus (inst1 u y) i) zero
    inst2 (row u a b) i y = monus one r * inst1 a y + r * inst1 b y := by
  change Syn.subst ![i,y] (row u a b) = _
  simp [row]

theorem before (hi : Γ ⊢[PRAAx] lt i (inst1 u y)) :
    Γ ⊢[PRAAx] inst2 (row u a b) i y ≐ inst1 a y := by
  have ne : Γ ⊢[PRAAx] neg (monus (inst1 u y) i ≐ zero) :=
    .impI (le_lt_absurd _ Prf.hyp0 hi.wk)
  rw [entry]
  ipra_rw* [eqb_of_ne ne,monus_zero]
  ipra_ring

theorem after (hi : Γ ⊢[PRAAx] le (inst1 u y) i) :
    Γ ⊢[PRAAx] inst2 (row u a b) i y ≐ inst1 b y := by
  rw [entry]
  ipra_rw* [eqb_of_eq hi,monus_self]
  ipra_ring

theorem positive (i : PTm n)
    (ha : Γ ⊢[PRAAx] le one (inst1 a y)) (hb : Γ ⊢[PRAAx] le one (inst1 b y)) :
    Γ ⊢[PRAAx] le one (inst2 (row u a b) i y) := by
  refine .orE (lt_or_le i (inst1 u y)) ?_ ?_
  · exact le_congr (.eqRefl _) (before u a b Prf.hyp0).eqSymm ha.wk
  · exact le_congr (.eqRefl _) (after u a b Prf.hyp0).eqSymm hb.wk

theorem product (hu : Γ ⊢[PRAAx] le (inst1 u y) f) :
    Γ ⊢[PRAAx] ap2 (prodF (row u a b)) f y ≐
      pw (inst1 a y) (inst1 u y) * pw (inst1 b y) (monus f (inst1 u y)) := by
  refine (congrAp2 (prodF _) (eq_add_of_le hu) (.eqRefl _)).eqTrans
    ((prod_split_at _ _ _ _).eqTrans (congrMul ?_ ?_))
  · ipra_prod_const [hi] using [subst_inst1]
    exact before u a b hi
  · ipra_prod_const [_hi] using [subst_inst1]
    exact (inst2_offB_pair _ _ _ _).eqTrans (after u a b (le_add_right _ _))

#print axioms positive
#print axioms product

end LeanProofs.IPRA.Foundations.TwoBlock
