import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplit

/-! One coordinate generates the ideal of the entire row in
Z/p². The coordinate and all quotients are literal programs, valid
also if every entry vanishes modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGenerator

open_ipra
open SpreadNeighborNormalize (norm data subst_data norm_at unit_pivot two_square)
open SpreadNeighborPivot (scan index found missed subst_index)
open SpreadNeighborTag (divide divide_at choose subst_choose yes no)
open SpreadNeighborDescent (at_index)
open SpreadNeighborPlaces (multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def position (v : PTm 2) (p i x : PTm n) :=
  choose v p i x (index v p i x) (index (divide v) p i (pairT p x))

def quotient (v : PTm 2) (p i x t : PTm n) :=
  let X := pairT p x
  choose v p i x (inst2 (norm v) t (data v (p*p) (index v p i x) x))
    (inst2 (norm (divide v)) t (data (divide v) p (index (divide v) p i X) X))

def factors (v : PTm 2) : PTm 2 :=
  quotient v (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def payload (p i x : PTm n) := pairT p (pairT i x)

ipra_subst position [subst_choose,subst_index]
ipra_subst quotient [subst_choose,subst_index,subst_data]
ipra_subst payload

theorem factors_at (v : PTm 2) (p i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (factors v) t (payload p i x) ≐ quotient v p i x t := by
  ipra_eval [factors,payload,subst_quotient]

theorem inside (v : PTm 2) (p i x : PTm n) :
    Γ ⊢[PRAAx] lt (position v p i x) (succ i) := by
  unfold position
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss
  · ipra_rw [yes _ _ hit]
    exact Common.succ_le_succ (Common.monus_le_self _ _)
  · ipra_rw [no _ _ miss]
    exact Common.succ_le_succ (Common.monus_le_self _ _)

private theorem reduced (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    let j := index v p i x
    let c := inst2 (norm v) t (data v p j x)
    Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ rem (c*inst2 v j x) p := by
  intro j c
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp,ht]
  · have cop := (unit_pivot hp (found v _ _ _ hit).andE₂.andE₁).andE₁
    unfold c
    ipra_rw [norm_at,mul_comm (PowerResidue.res _ _ _) _]
    exact (PowerResidue.res_spec hp.andE₁ cop).eqSymm
  · have all := missed v _ _ _ miss
    have hj : le (succ i) (scan v p i x) :: Γ ⊢[PRAAx] lt j (succ i) := Common.succ_le_succ (Common.monus_le_self _ _)
    refine (at_index _ _ _ _ _ all ht).eqTrans ?_
    refine .eqTrans ?_ (Euler.rem_mul_rem hp.andE₁ _ _)
    ipra_rw [at_index _ _ _ _ _ all hj,mul_zero,rem_zero]

theorem generated (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) (p*p) ≐
      rem (inst2 v (position v p i x) x * quotient v p i x t) (p*p) := by
  unfold position quotient
  ipra_rcases lt_or_le (scan v p i x) (succ i) as hit | miss with [hp,ht]
  · have cop := (unit_pivot hp (found v _ _ _ hit).andE₂.andE₁).andE₂
    ipra_rw* [yes _ _ hit,norm_at]
    exact (PowerResidue.res_spec (two_square hp.andE₁) cop).eqSymm
  · let j := index (divide v) p i (pairT p x)
    have small := at_index _ _ _ _ _ (missed v _ _ _ miss) ht
    have pivot := at_index v _ _ _ j (missed v _ _ _ miss)
      (Common.succ_le_succ (Common.monus_le_self _ _))
    have e := reduced (divide v) p i (pairT p x) t hp ht
    dsimp only at e
    ipra_rw [divide_at v p t x,divide_at v p j x] at e
    ipra_rw* [no _ _ miss]
    refine .eqTrans ?_ (congrAp2 remF (mul_comm _ _) (.eqRefl _))
    exact SpreadNeighborScale.lift_entry hp.andE₁ small pivot e

theorem factorization (v : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] multiple (factors v) v p i (payload p i x) x (inst2 v (position v p i x) x) := by
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_position,subst_payload]
  ipra_rw [factors_at]
  exact generated v _ _ _ _ hp ht

#print axioms inside
#print axioms factorization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGenerator
