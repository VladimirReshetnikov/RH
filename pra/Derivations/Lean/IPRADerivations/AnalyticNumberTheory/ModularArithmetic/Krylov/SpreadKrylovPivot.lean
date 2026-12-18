import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovAuxiliary
import IPRADerivations.Core.SumTactics

/-! A single unknown summand can be recovered modulo p.
This will recover one entry of a row from its value on a
Krylov vector and the entries already known. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def afterEq (f : PTm 2) (p N j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift j) (var 0) ⟶
    rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift p) ≐
    rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift p))

ipra_subst afterEq [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem after_at (f : PTm 2) (p N j x y i : PTm n)
    (h : Γ ⊢[PRAAx] afterEq f p N j x y) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] rem (inst2 f i x) p ≐ rem (inst2 f i y) p := by
  ipra_elim h at i with [hi,hj] using [afterEq]

theorem sum_pivot (f : PTm 2) (p N j x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] equalMod f p j x y)
    (b : Γ ⊢[PRAAx] afterEq f p N j x y)
    (e : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) p ≐ rem (ap2 (sumF f) N y) p) :
    Γ ⊢[PRAAx] rem (inst2 f j x) p ≐ rem (inst2 f j y) p := by
  have pos := Common.pos_of_two_le hp
  have front := rem_sum_congr f f x y j pos a
  have back : Γ ⊢[PRAAx]
      rem (ap2 (sumF (offB f)) (monus N (succ j)) (pairT (succ j) x)) p ≐
      rem (ap2 (sumF (offB f)) (monus N (succ j)) (pairT (succ j) y)) p := by
    refine rem_sum_congr _ _ _ _ _ pos ?_
    ipra_enter [hi] with [hj,b] using [subst_afterEq]
    ipra_scope i sh Δ shifting [j]
    have low := le_add_right (Γ := Δ) (succ j') i
    have high := le_congr (add_succ _ _) (eq_add_of_le hj).eqSymm (add_le_add_left (succ j') hi)
    ipra_rw [inst2_offB_pair,inst2_offB_pair] using [subst_inst2]
    exact after_at _ _ _ _ _ _ _ b high low
  ipra_rw [SumTactics.sum_split_of_le f hj,SumTactics.sum_split_of_le f hj,
    sum_succ',sum_succ',add_comm (_ + inst2 f j x),add_comm (_ + inst2 f j y)] at e
  have s := rem_cancel pos (e.eqTrans (rem_add_congr pos back.eqSymm (.eqRefl _)))
  exact rem_cancel pos (s.eqTrans (rem_add_congr pos front.eqSymm (.eqRefl _)))

theorem cancel_pivot (p d x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (u : Γ ⊢[PRAAx] gcd d p ≐ one)
    (e : Γ ⊢[PRAAx] rem (d*x) p ≐ rem (d*y) p) :
    Γ ⊢[PRAAx] rem x p ≐ rem y p :=
  (PowerResidue.res_unique hp u (Euler.rem_lt hp x) ((Euler.rem_mul_rem hp d x).eqTrans e)).eqTrans
    (PowerResidue.res_unique hp u (Euler.rem_lt hp y) (Euler.rem_mul_rem hp d y)).eqSymm

#print axioms sum_pivot
#print axioms cancel_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
