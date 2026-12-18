import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLastRow
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion

/-! # One basis change for all last-row perturbations of a Hessenberg matrix

Conjugating by the Krylov matrix sends the entire family to the family
of companions. The inverse sends every companion back to a matrix
whose rows before the last agree with the original Hessenberg matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d A B T L i : PTm n}

theorem companion_unit_row (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p d d))
    (h : Γ ⊢[PRAAx] companion p d A) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d A i ≐ row p d d (unit p d) (succ i) :=
  (row_eq _ _ _ _ (mul_unit hp ha).eqSymm).eqTrans
    (companion_shift _ (le_trans Common.one_le_two hp) h hi)

theorem companion_head (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (a : Γ ⊢[PRAAx] companion p d A) (b : Γ ⊢[PRAAx] companion p d B) :
    Γ ⊢[PRAAx] sameHead p d A B := by
  unfold sameHead
  ipra_enter [hi] with [hp,ha,hb,a,b] using [subst_size,subst_companion,subst_row]
  exact (companion_unit_row hp ha a hi).eqTrans (companion_unit_row hp hb b hi).eqSymm

private theorem conjugated_row (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sameHead p d A T) (v : Γ ⊢[PRAAx] hessenberg p d T)
    (a : Γ ⊢[PRAAx] mul p d d d (cyclicRows p d T) L ≐ unit p d)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d (conjugate p d (cyclicRows p d T) L A) i ≐
      row p d d (unit p d) (succ i) := by
  have u := le_trans Common.one_le_two hp
  have hd := le_trans (Common.one_le_succ _) (le_of_lt hi)
  have r := (sameHead_at (sameHead_left u h (unitLower_last (cyclicRows_lower hp v) hd)) hi).eqTrans
    (cyclicRows_step _ u hi).eqSymm
  exact (row_mul _ _ _ _ u (le_of_lt hi)).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) r).eqTrans
    ((row_mul _ _ _ _ u hi).eqSymm.eqTrans (row_eq _ _ _ _ a)))

theorem hessenberg_to_companion (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sameHead p d A T) (v : Γ ⊢[PRAAx] hessenberg p d T)
    (a : Γ ⊢[PRAAx] mul p d d d (cyclicRows p d T) L ≐ unit p d) :
    Γ ⊢[PRAAx] companion p d (conjugate p d (cyclicRows p d T) L A) := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,h,v,a] using [subst_entry,subst_cyclicRows,subst_conjugate,subst_hessenberg,
    subst_mul,subst_unit,subst_sameHead]
  refine (same_row_entry (le_trans Common.one_le_two hp) (le_of_lt hi) hi hj
    (conjugated_row hp h v a hi)).eqTrans ?_
  exact (unit_at hp hi hj).eqTrans (Permutation.eqb_swap
    (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm))

theorem companion_to_hessenberg (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] lt T (size p d d)) (v : Γ ⊢[PRAAx] hessenberg p d T)
    (a : Γ ⊢[PRAAx] mul p d d d L (cyclicRows p d T) ≐ unit p d)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (c : Γ ⊢[PRAAx] companion p d A) :
    Γ ⊢[PRAAx] sameHead p d (conjugate p d L (cyclicRows p d T) A) T := by
  have u := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] sameHead p d T T := by
    unfold sameHead
    ipra_enter [_hi] using [subst_row]
    exact .eqRefl _
  have f := hessenberg_to_companion hp e v (reverse_inverse hp (cyclicRows_lt _ _ u) a)
  have b := companion_head hp ha (conjugate_lt _ _ _ _ u) c f
  have r := sameHead_conjugate (cyclicRows p d T) u b (lower_inverse_last hp hd (cyclicRows_lower hp v) a)
  ipra_rw [conjugate_inverse hp a ht] at r using [subst_sameHead]
  exact r

#print axioms hessenberg_to_companion
#print axioms companion_to_hessenberg

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
