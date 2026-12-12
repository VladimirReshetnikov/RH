import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdeal

/-! Pivot and normal coefficients of a row over ℤ/p².
The pivot generates the ideal of the entire row. The correction
coefficient is defined to be zero on a zero row so that the
corresponding positive matrix will be literally the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalPivot

open_ipra
open SpreadNeighborIdeal (step subst_step product killed)
open SpreadNeighborGenerator (position subst_position inside quotient subst_quotient generated)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPivot (silent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pivot (v : PTm 2) (p i x : PTm n) := inst2 v (position v p i x) x

def period (v : PTm 2) (p i x : PTm n) := step (pivot v p i x) (p*p)

def adjust (v : PTm 2) (p i x t : PTm n) :=
  monus one (eqb (period v p i x) one) * quotient v p i x t

ipra_subst pivot [subst_position]
ipra_subst period [subst_step,subst_pivot]
ipra_subst adjust [subst_period,subst_quotient]

theorem pivot_divides (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] dvd (gcd (pivot v p i x) (p*p)) (inst2 v t x) :=
  SpreadNeighborIdeal.divides_residue (Common.pos_of_two_le (two_square hp.andE₁))
    (generated v _ _ _ _ hp ht)

theorem positive (v : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] period v p i x ≐ succ (pred (period v p i x)) := by
  have pos := Common.pos_of_two_le (two_square hp)
  have r := product (pivot v p i x) pos
  refine .orE (zero_or_succ (period v p i x)) ?_ Prf.hyp0
  exact .botE _ (succ_ne_zero (pos.wk.eqSymm.eqTrans
    (r.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)))))

theorem zero_case (v : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] silent v (p*p) i x) :
    Γ ⊢[PRAAx] (gcd (pivot v p i x) (p*p) ≐ p*p) ⋏ (period v p i x ≐ one) :=
  SpreadNeighborIdeal.full (Common.pos_of_two_le (two_square hp))
    (SpreadNeighborDescent.at_index _ _ _ _ _ h (inside v p i x))

theorem adjust_zero (v : PTm 2) (p i x t : PTm n) (h : Γ ⊢[PRAAx] period v p i x ≐ one) :
    Γ ⊢[PRAAx] adjust v p i x t ≐ zero := by
  unfold adjust
  ipra_rw [eqb_of_eq h,monus_self,zero_mul]

theorem adjusted (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) (p*p) ≐ rem (pivot v p i x * adjust v p i x t) (p*p) := by
  have e := generated v p i x t hp ht
  ipra_rcases eq_or_ne (period v p i x) one as z | nz with [hp,e]
  · have pos := Common.pos_of_two_le (two_square hp.andE₁)
    have a : _ ⊢[PRAAx] rem (pivot v p i x) (p*p) ≐ zero :=
      (congrAp2 remF ((Common.mul_one_right _).eqSymm.eqTrans
        (congrMul (.eqRefl _) z.eqSymm)) (.eqRefl _)).eqTrans (killed _ pos)
    ipra_rw [adjust_zero v p i x t z,mul_zero,rem_zero]
    exact e.eqTrans ((rem_mul_congr pos (a.eqTrans (rem_zero _).eqSymm) (.eqRefl _)).eqTrans
      ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _)))
  · unfold adjust
    ipra_rw [eqb_of_ne nz,monus_zero,one_mul]
    exact e

theorem row_killed (v : PTm 2) (p i x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x * period v p i x) (p*p) ≐ zero := by
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  have k := killed (Γ := Γ) (pivot v p i x) pos
  refine (rem_mul_congr pos (generated v p i x t hp ht) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF (show Γ ⊢[PRAAx] pivot v p i x * quotient v p i x t * period v p i x ≐
    pivot v p i x * period v p i x * quotient v p i x t from by ipra_ring) (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr pos (k.eqTrans (rem_zero _).eqSymm) (.eqRefl _)).eqTrans
    ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms pivot_divides
#print axioms adjusted
#print axioms zero_case
#print axioms row_killed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalPivot
