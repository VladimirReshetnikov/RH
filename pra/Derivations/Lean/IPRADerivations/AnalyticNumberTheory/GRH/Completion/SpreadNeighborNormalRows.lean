import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalPivot

/-! A single correction column c gives the sparse normal form
B = I + c eⱼᵗ. The pivot row of B is e eⱼᵗ where e is the order
of the pivot. Each row of B annihilates the marked vector. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalRows

open_ipra
open SpreadNeighborGenerator (position subst_position inside)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborNormalPivot
open SpreadNeighborPivot (silent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (v : PTm 2) (p i x t : PTm n) :=
  let hit := eqb t (position v p i x)
  hit * pred (period v p i x) + monus one hit * (pred (p*p) * adjust v p i x t)

def entry (v : PTm 2) (p i x t k : PTm n) :=
  eqb t k + correction v p i x t * eqb (position v p i x) k

ipra_subst correction [subst_position,subst_period,subst_adjust]
ipra_subst entry [subst_correction,subst_position]

theorem at_pivot (v : PTm 2) (p i x : PTm n) :
    Γ ⊢[PRAAx] correction v p i x (position v p i x) ≐ pred (period v p i x) := by
  dsimp only [correction]
  ipra_rw [eqb_of_eq (.eqRefl (position v p i x)),one_mul,monus_self,zero_mul,add_zero]

theorem off_pivot (v : PTm 2) (p i x t : PTm n)
    (h : Γ ⊢[PRAAx] neg (t ≐ position v p i x)) :
    Γ ⊢[PRAAx] correction v p i x t ≐ pred (p*p)*adjust v p i x t := by
  dsimp only [correction]
  ipra_rw [eqb_of_ne h,zero_mul,monus_zero,one_mul,zero_add]

private theorem scale {e : PTm n} (s : PTm n) (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] s + pred e*s ≐ e*s := by
  refine .eqTrans ?_ (congrMul he.eqSymm (.eqRefl _))
  ipra_ring

theorem pivot_row (v : PTm 2) (p i x k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] entry v p i x (position v p i x) k ≐
      period v p i x * eqb (position v p i x) k := by
  unfold entry
  ipra_rw [at_pivot]
  exact scale _ (positive v p i x hp)

theorem zero_case_entry (v : PTm 2) (p i x t k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] silent v (p*p) i x) :
    Γ ⊢[PRAAx] entry v p i x t k ≐ eqb t k := by
  have z := (zero_case _ _ _ _ hp h).andE₂
  dsimp only [entry,correction]
  ipra_rw [adjust_zero v p i x t z,z]
  unfold one
  ipra_rw [pred_succ]
  ipra_ring

theorem vanishes (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x + correction v p i x t * pivot v p i x) (p*p) ≐ zero := by
  ipra_rcases eq_or_ne t (position v p i x) as hit | miss with [hp,ht]
  · ipra_rw [hit,at_pivot] using [subst_correction]
    refine (congrAp2 remF (scale _ (positive v p i x hp.andE₁)) (.eqRefl _)).eqTrans ?_
    exact (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
      (SpreadNeighborIdeal.killed _ (Common.pos_of_two_le (two_square hp.andE₁)))
  · ipra_rw [off_pivot v p i x t miss,mul_assoc,mul_comm (adjust v p i x t) _]
    exact SpreadNeighborTest.difference (two_square hp.andE₁) (adjusted v p i x t hp ht)

#print axioms pivot_row
#print axioms zero_case_entry
#print axioms vanishes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalRows
