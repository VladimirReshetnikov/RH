import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowProfile
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExponential

/-! # Grouping consecutive places with the same row lengths

Within one block the row factorial product is raised to the block length
and the number of boxes is multiplied by that length. Appending another
block multiplies the factorial products and adds the box counts. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (heights subst_heights)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g f : PTm 2}
  {D d y N a K j x F C M : PTm n}

def profileBlock (g : PTm 2) (D d N y a K : PTm n) (f : PTm 2) (x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift K) ⟶ rowProfile g (Syn.shift D) (Syn.shift d) (Syn.shift N)
    (Syn.shift y) (Syn.shift a + var 0) f (Syn.shift x))

def profilePrefix (g : PTm 2) (D d N y a F C : PTm n) :=
  rowFactor g D d a N y ≐ F ⋏ ap2 (sumF (groupSizes g)) a (groupParameters D d N y) ≐ C

ipra_subst profileBlock
ipra_subst profilePrefix

theorem profileBlock_at (p : Γ ⊢[PRAAx] profileBlock g D d N y a K f x)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rowProfile g D d N y (a+j) f x := by
  ipra_elim p at j with [hj] using [profileBlock,subst_rowProfile]

private theorem first (p : Γ ⊢[PRAAx] profileBlock g D d N y zero K f x)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rowProfile g D d N y j f x := by
  have h := profileBlock_at p hj
  ipra_rw [zero_add j] at h using [subst_rowProfile]
  exact h

theorem profile_start (hN : Γ ⊢[PRAAx] heights D d N)
    (p : Γ ⊢[PRAAx] profileBlock g D d N y zero K f x) :
    Γ ⊢[PRAAx] profilePrefix g D d N y K
      (pw (ap2 (prodF (fact f)) N x) K) (K*ap2 (sumF f) N x) := by
  refine .andI (prod_const_of _ _ _ _ ?_) (sum_const_of _ _ _ _ ?_)
  · ipra_enter [hj] with [p] using [subst_profileBlock,subst_groupParameters,subst_ap2]
    exact (groupFactorials_at _ _ _ _ _ _).eqTrans (groupFactorial_of_profile (first p hj))
  · ipra_enter [hj] with [p,hN] using [subst_profileBlock,subst_groupParameters,subst_ap2,subst_heights]
    exact (groupSizes_at _ _ _ _ _ _).eqTrans (groupSize_of_profile hN (first p hj))

theorem profile_extend (hN : Γ ⊢[PRAAx] heights D d N)
    (pre : Γ ⊢[PRAAx] profilePrefix g D d N y a F C)
    (p : Γ ⊢[PRAAx] profileBlock g D d N y a K f x) :
    Γ ⊢[PRAAx] profilePrefix g D d N y (a+K)
      (F*pw (ap2 (prodF (fact f)) N x) K) (C+K*ap2 (sumF f) N x) := by
  refine .andI ((prod_split_at _ a K _).eqTrans (congrMul pre.andE₁ (prod_const_of _ _ _ _ ?_)))
    ((sum_split _ a K _).eqTrans (congrAdd pre.andE₂ (sum_const_of _ _ _ _ ?_)))
  · ipra_enter [hj] with [p] using [subst_profileBlock,subst_groupParameters,subst_ap2]
    exact (inst2_offB_pair _ _ _ _).eqTrans ((groupFactorials_at _ _ _ _ _ _).eqTrans
      (groupFactorial_of_profile (profileBlock_at p hj)))
  · ipra_enter [hj] with [p,hN] using [subst_profileBlock,subst_groupParameters,subst_ap2,subst_heights]
    exact (inst2_offB_pair _ _ _ _).eqTrans ((groupSizes_at _ _ _ _ _ _).eqTrans
      (groupSize_of_profile hN (profileBlock_at p hj)))

theorem profile_total (all : Γ ⊢[PRAAx] covers g d M y) (size : Γ ⊢[PRAAx] M ≐ a)
    (pre : Γ ⊢[PRAAx] profilePrefix g D d N y a F C) :
    Γ ⊢[PRAAx] rowFactor g D d M N y ≐ F ⋏ heightSum D d ≐ C :=
  .andI ((congrAp2 _ size (.eqRefl _)).eqTrans pre.andE₁)
    ((groupSizes_sum_of_covers D N all).eqSymm.eqTrans ((congrAp2 _ size (.eqRefl _)).eqTrans pre.andE₂))

#print axioms subst_profileBlock
#print axioms subst_profilePrefix
#print axioms profileBlock_at
#print axioms profile_start
#print axioms profile_extend
#print axioms profile_total

end LeanProofs.IPRA.Analysis.GaussianFillingAction
