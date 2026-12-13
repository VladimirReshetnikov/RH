import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionTranslation

/-! Projectors constructed from packet sums commute with every lifted action. The proof uses the inverse translation on the column space to obtain equality on entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (subst_contract)
open SpreadPacketAction
open SpreadRestriction (inclusion)
open SpreadProjectorSize (onto)
open SpreadSplit.RegularFrame (contains stable_onto subst_stable)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (subst_same)
open SpreadOrthogonalProjector (subst_adjoint)
open GaussianRationalRightMapRank (subst_rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem preserve (f g : PTm 2) (A M z : PTm n)
    (a : Γ ⊢[PRAAx] inclusion f g M M z) (b : Γ ⊢[PRAAx] inclusion g f M M z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant f A M z)
    (h : Γ ⊢[PRAAx] contains (onto A M M) A M M)
    (o : Γ ⊢[PRAAx] orthogonal (onto A M M) M) :
    Γ ⊢[PRAAx] SpreadPacketAction.invariant f (onto A M M) M z := by
  have t := contract_of_inverse _ _ _ _ a b
  have u := stable_onto f _ _ _ _ t.andE₁ (translate _ _ _ _ _ _ a b w h)
  have v := stable_onto g _ _ _ _ t.andE₂.andE₁
    (translate _ _ _ _ _ _ b a (undo _ _ _ _ _ b w) h)
  unfold SpreadPacketAction.invariant invariantRow
  ipra_enter [hi,hj] with [t,u,v,o] using [subst_cell,subst_contract,subst_stable,orthogonal,subst_same,subst_adjoint,subst_rightMap]
  exact SpreadSplit.RegularFrame.invariant _ _ _ _ _ _ _ t o.andE₁ u v hi hj

theorem range_fixed (r p q : PTm 2) (A G K C y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (a : Γ ⊢[PRAAx] laws r p q G C y)
    (h : Γ ⊢[PRAAx] labels p q G y) :
    Γ ⊢[PRAAx] fixed r (range r A G K C y) G K C y := by
  have w := kernel_fixed r p q A G K C y hk a h
  unfold fixed
  ipra_enter [hg] with [hk,a] using [subst_invariant,subst_range,subst_laws]
  exact preserve _ _ _ _ _ (lift_inverse _ _ _ _ _ hk (left _ _ _ _ _ _ _ a hg))
    (lift_inverse _ _ _ _ _ hk (right _ _ _ _ _ _ _ a hg))
    (by simpa only [Syn.shift,subst_kernel] using w.allOpen.wk.impE hg) (range_columns _ _ _ _ _ _) (range_projection _ _ _ _ _ _)

#print axioms preserve
#print axioms range_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
