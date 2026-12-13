import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionEquivariance

/-! Reflection in the span of the packet sum respects simultaneous translation of the two indices. The identity term is invariant by injectivity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (qsub)
open GaussianRationalFiberVandermonde (delta)
open SpreadGramError (sub_congr)
open SpreadCodedMatrixAlgebra (matId_at matSub_at)
open SpreadPacketAction (invariantRow invariant_at subst_invariant fixed laws subst_laws labels
  lift_inverse left)
open SpreadRestriction (image inclusion subst_inclusion delta_image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reflection_at (P M i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (reflection P M) i j ≐ qsub (qsub (delta i j) (cell P i j)) (cell P i j) :=
  (matSub_at _ _ _ _ _ _ hi hj).eqTrans (sub_congr
    ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (sub_congr (matId_at _ _ _ hi hj) (.eqRefl _))) (.eqRefl _))

theorem reflection_preserved (f g : PTm 2) (P M z : PTm n)
    (a : Γ ⊢[PRAAx] inclusion f g M M z)
    (w : Γ ⊢[PRAAx] SpreadPacketAction.invariant f P M z) :
    Γ ⊢[PRAAx] SpreadPacketAction.invariant f (reflection P M) M z := by
  unfold SpreadPacketAction.invariant invariantRow
  ipra_enter [hi,hj] with [a,w] using [subst_cell,subst_inclusion,subst_invariant,subst_reflection]
  have u := image _ _ _ _ _ _ a hi
  have v := image _ _ _ _ _ _ a hj
  have d := delta_image _ _ _ _ _ u.andE₂ v.andE₂
  have t := invariant_at _ _ _ _ _ _ w hi hj
  exact (reflection_at _ _ _ _ u.andE₁ v.andE₁).eqTrans
    ((sub_congr (sub_congr d t) t).eqTrans (reflection_at _ _ _ _ hi hj).eqSymm)

theorem reflection_fixed (r p q : PTm 2) (P G K C y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (a : Γ ⊢[PRAAx] laws r p q G C y)
    (w : Γ ⊢[PRAAx] fixed r P G K C y) :
    Γ ⊢[PRAAx] fixed r (reflection P (K*C)) G K C y := by
  unfold fixed
  ipra_enter [hg] with [hk,a] using [subst_invariant,subst_reflection,subst_laws]
  exact reflection_preserved _ _ _ _ _ (lift_inverse _ _ _ _ _ hk (left _ _ _ _ _ _ _ a hg))
    (w.allOpen.wk.impE hg)

#print axioms reflection_at
#print axioms reflection_preserved
#print axioms reflection_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
