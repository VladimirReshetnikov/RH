import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadPositiveDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveGram
import IPRADerivations.Core.IntOrder

/-! Two real column vectors of the same squared norm have inner
product at most that norm. The slack used at each coordinate is
the exact square of the signed difference. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram

open_ipra
open FiniteGramEnergy (entry)
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_order {m : ℕ} (σ : Fin n → PTm m) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp [zle]

private theorem next (A : ZB3) (L g h x : PTm n)
    (ih : Γ ⊢[PRAAx] zle (dot A A L g h x x + dot A A L g h x x)
      (dot A A L g g x x + dot A A L h h x x)) :
    Γ ⊢[PRAAx] zle (dot A A (succ L) g h x x + dot A A (succ L) g h x x)
      (dot A A (succ L) g g x x + dot A A (succ L) h h x x) := by
  let u := dot A A L g h x x + dot A A L g h x x
  let v := dot A A L g g x x + dot A A L h h x x
  let t := entry A L g x - entry A L h x
  let d := ad t.pos t.neg
  refine zle_of_toZ (monus (v.pos + u.neg) (u.pos + v.neg) + d*d) ?_
  have e : ZT.toZ Γ u + Groth.ι (Q.mk Γ (monus (v.pos + u.neg) (u.pos + v.neg))) =
      ZT.toZ Γ v := zle_toZ ih
  rw [Q.mk_add,map_add,← sq_nat (Γ := Γ) t,ZT.toZ_sq]
  simp only [ZT.toZ_add,dot_succ,t,ZT.toZ_sub]
  rw [show ZT.toZ Γ u = _ from ZT.toZ_add _ _,show ZT.toZ Γ v = _ from ZT.toZ_add _ _] at e
  linear_combination e

theorem twice (A : ZB3) (L g h x : PTm n) :
    Γ ⊢[PRAAx] zle (dot A A L g h x x + dot A A L g h x x)
      (dot A A L g g x x + dot A A L h h x x) := by
  ipra_binduct_upto L using [subst_order,ZT.subst_add,subst_dot]
  · refine zle_of_toZ zero ?_
    simp only [ZT.toZ_add,dot_zero,Q.mk_zero,map_zero,_root_.add_zero]
  · ipra_step [ih,_hi] using [subst_order,ZT.subst_add,subst_dot]
    exact next A _ _ _ _ ih

theorem dominated (A : ZB3) (L g h x u v : PTm n)
    (gg : Γ ⊢[PRAAx] ZT.eq (dot A A L g g x x) (ZT.ofNat u))
    (hh : Γ ⊢[PRAAx] ZT.eq (dot A A L h h x x) (ZT.ofNat u))
    (gh : Γ ⊢[PRAAx] ZT.eq (dot A A L g h x x) (ZT.ofNat v)) :
    Γ ⊢[PRAAx] le v u := by
  have e := zle_toZ (twice (Γ := Γ) A L g h x)
  simp only [ZT.toZ_add,ZT.toZ_eq gg,ZT.toZ_eq hh,ZT.toZ_eq gh,ZT.toZ_ofNat] at e
  apply Common.mul_cancel_le Common.one_le_two
  let c := dot A A L g h x x + dot A A L g h x x
  let d := dot A A L g g x x + dot A A L h h x x
  refine le_of_eq_add (d := monus (d.pos + c.neg) (c.pos + d.neg)) ?_
  ipra_lc -e

#print axioms dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveGram
