import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockFourier

/-! A unit word at a used address selects precisely that support
entry. For unequal addresses the digit vanishes even if the
second address is beyond the support word. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transposedPosition (N h : PTm n) :=
  position N (fstT h) (sndT (sndT h)) (fstT (sndT h))

ipra_subst transposedPosition

theorem read_position (N t r c : PTm n) :
    Γ ⊢[PRAAx] transposedPosition N (pairT t (pairT c r)) ≐ position N t r c := by
  unfold transposedPosition
  ipra_pair_simp using [subst_position]

theorem unit_off (p m a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] digit p (unitVector p m a) b ≐ zero := by
  ipra_cases (lt_or_le b m) as [low,high] with [hp,ne]
  · exact (unit_digit _ _ _ _ hp low).eqTrans (eqb_of_ne ne)
  · exact coef_high_zero (le_trans Common.one_le_two hp) (unit_lt _ _ _ hp) high

theorem address_unit (D : PTm 3) (E : PTm 2) (p N m z t r c l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] returnsAt D E m z t c r) (b : Γ ⊢[PRAAx] returnsAt D E m z l j i)
    (low : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m) :
    Γ ⊢[PRAAx] digit p (unitVector p m (inst3 D c r (pairT t z))) (inst3 D j i (pairT l z)) ≐
      eqb (position N t r c) (position N l i j) := by
  ipra_cases (eq_or_ne (inst3 D c r (pairT t z)) (inst3 D j i (pairT l z))) as [hit,miss]
    with [hp,hr,hc,hi,hj,a,b,low]
  · have small := lt_congr hit (.eqRefl _) low
    have same := (a.impE low).eqSymm.eqTrans ((congrInst2 E hit (.eqRefl z)).eqTrans (b.impE small))
    refine (unit_digit _ _ _ _ hp small).eqTrans ((eqb_of_eq hit).eqTrans (Prf.eqSymm (eqb_of_eq ?_)))
    refine (read_position _ _ _ _).eqSymm.eqTrans (Prf.eqTrans ?_ (read_position _ _ _ _))
    ipra_rw [same] using [subst_transposedPosition]
  · refine (unit_off _ _ _ _ hp miss).eqTrans (Prf.eqSymm (eqb_of_ne ?_))
    ipra_enter [eq] with [hr,hc,hi,hj,miss]
    ipra_rcases position_unique _ _ _ _ _ _ _ hr hc hi hj eq as ⟨el,ei,ej⟩
    exact miss.impE (congrInst3 D ej ei (congrPairT el (.eqRefl _)))

#print axioms address_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
