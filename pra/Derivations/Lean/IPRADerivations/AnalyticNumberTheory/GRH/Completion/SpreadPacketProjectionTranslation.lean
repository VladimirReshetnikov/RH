import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRange

/-! Simultaneous invariance turns a row permutation into a linear combination of columns. Consequently the computed column space is stable under the permutation and its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical_congr)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadPacketAction (invariant invariantRow invariant_at subst_invariant commute)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion image)
open SpreadOrthogonalProjector (product_canonical)
open SpreadMatrixTrace (same row read chain subst_same)
open SpreadSplit.RegularFrame (contains subst_contains stable move move_at subst_move
  replace_columns combinations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem undo (f g : PTm 2) (A M z : PTm n)
    (b : Γ ⊢[PRAAx] inclusion g f M M z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant f A M z) :
    Γ ⊢[PRAAx] SpreadPacketAction.invariant g A M z := by
  unfold SpreadPacketAction.invariant invariantRow
  ipra_enter [hi,hj] with [b,w] using [subst_cell,subst_inclusion,subst_invariant]
  have u := image _ _ _ _ _ _ b hi
  have v := image _ _ _ _ _ _ b hj
  have t := invariant_at _ _ _ _ _ _ w u.andE₁ v.andE₁
  ipra_rw [u.andE₂,v.andE₂] at t using [subst_cell]
  exact t.eqSymm

theorem moved (f g : PTm 2) (P A M z : PTm n)
    (a : Γ ⊢[PRAAx] inclusion f g M M z)
    (h : Γ ⊢[PRAAx] contains P A M M) :
    Γ ⊢[PRAAx] same (move f A M M z) (rightMap (select f M M z) A M M M) M M := by
  unfold same row
  ipra_enter [hi,hj] with [a,h] using [subst_cell,subst_rightMap,subst_select,subst_inclusion,
    subst_move,subst_contains]
  have u := (image _ _ _ _ _ _ a hi).andE₁
  have c := canonical_congr (read h u hj).eqSymm (product_canonical _ _ _ _ _ _ _ u hj)
  exact (move_at _ _ _ _ _ _ _ hi hj).eqTrans
    ((recode_eq _ c).eqSymm.eqTrans (select_at f _ _ _ _ _ _ _ hi hj u).eqSymm)

theorem translate (f g : PTm 2) (P A M z : PTm n)
    (a : Γ ⊢[PRAAx] inclusion f g M M z) (b : Γ ⊢[PRAAx] inclusion g f M M z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant f A M z) (h : Γ ⊢[PRAAx] contains P A M M) :
    Γ ⊢[PRAAx] stable f P A M M z :=
  replace_columns P _ _ M M (chain (moved f g P A M z a h) (commute f g A M z a b w))
    (combinations P A (select f M M z) M M M h)

#print axioms undo
#print axioms moved
#print axioms translate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
