import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwistInjection

/-! # Removing the tail of a companion twist by a change of basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t D T X S Z A E V : PTm n}

theorem twist_conjugate (Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hd : Γ ⊢[PRAAx] lt D (size p k k))
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (hv : Γ ⊢[PRAAx] lt V (size p k t))
    (a : Γ ⊢[PRAAx] add p k t V E ≐ A) :
    Γ ⊢[PRAAx] conjugate p N (blockShear p N k t V) (blockShear p N k t (sub p k t zero V))
      (triangular p N k t D (twist p k t D T Z A V) T) ≐
      triangular p N k t D (add p k t (mul p k k t D E) Z) T := by
  have u := le_trans Common.one_le_two hp
  have b := blockShear_basis hp hn hv
  have w := (mul_eq p k k t (.eqRefl D) a.eqSymm).eqTrans (mul_add _ _ _ _ _ _ u)
  have e := (twist_balance k t D T Z A V u).eqSymm.eqTrans
    ((add_eq _ _ _ w (.eqRefl _)).eqTrans (add_assoc _ _ _ _ _ u))
  refine (mul_eq _ _ _ _ ?_ (.eqRefl _)).eqTrans
    (mul_restore hp (basisChange_reverse hp b) (triangular_lt _ _ _ u hn))
  exact (blockShear_left _ hp hn hd (twist_lt _ _ _ _ _ _ _ u) ht).eqTrans
    ((triangular_eq _ _ _ _ (.eqRefl _) e (.eqRefl _)).eqTrans
      (blockShear_right _ hp hn hd (add_lt _ _ _ _ u) ht).eqSymm)

/-- The change in the upper block produced by a shear along the first basis vector. -/
def lineBlock (p k l t D Z X : PTm n) :=
  add p k t (mul p k k t D (vertical p one l t X zero)) Z

ipra_subst lineBlock [subst_add,subst_mul,subst_vertical]

theorem lineTwist_conjugate (Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hd : Γ ⊢[PRAAx] lt D (size p k k)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hs : Γ ⊢[PRAAx] lt S (size p l t)) :
    let V := vertical p one l t zero S
    Γ ⊢[PRAAx] conjugate p N (blockShear p N k t V) (blockShear p N k t (sub p k t zero V))
      (triangular p N k t D (lineTwist p k l t D T Z X S) T) ≐
      triangular p N k t D (lineBlock p k l t D Z X) T := by
  have u := le_trans Common.one_le_two hp
  refine twist_conjugate Z hp hn hd ht (vertical_lt _ _ _ u hk) ?_
  exact (vertical_add _ _ _ _ _ u hk).eqTrans (vertical_eq _ _ _ _
    ((add_comm _ _ _ _ u).eqTrans (add_zero u hx)) (add_zero u hs))

#print axioms twist_conjugate
#print axioms lineTwist_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
