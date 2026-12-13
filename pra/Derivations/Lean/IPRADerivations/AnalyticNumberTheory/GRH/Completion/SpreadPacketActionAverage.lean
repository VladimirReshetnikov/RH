import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionTwoSided
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionKernel

/-! A simultaneous translation of both indices merely reindexes the kernel sum. This proves commutation with the actual ambient operators for every seed matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract)
open SpreadSplit.RegularFrame (reindex)
open SpreadRestriction (image)
open SpreadGreedyStack (target)
open SpreadInducedAction (stable)
open HeckeColengthFiniteInvolution (boundedLeftInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem entry_fixed (r p q : PTm 2) (A G K C g y i j : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] division r p G C g y)
    (h : Γ ⊢[PRAAx] contract p q G (pairT g y))
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    Γ ⊢[PRAAx] kernelEntry r A G K i j y ≐
      kernelEntry r A G K (move r K i g y) (move r K j g y) y := by
  refine reindex _ _ _ _ _ _ _ _ h ?_
  ipra_enter [hu] with [hi,hj,hk,e] using [subst_kernelData,subst_move,subst_division]
  have t := division_at _ _ _ _ _ _ _ e hu
  have a := move_comp _ _ _ _ _ _ _ _ hk hi t
  have b := move_comp _ _ _ _ _ _ _ _ hk hj t
  refine (summand_at _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (summand_at _ _ _ _ _ _ _).eqSymm)
  ipra_rw [a,b] using [subst_cell]

theorem kernel_fixed_at (r p q : PTm 2) (A G K C g y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] laws r p q G C y) (hg : Γ ⊢[PRAAx] lt g G)
    (h : Γ ⊢[PRAAx] contract p q G (pairT g y)) :
    Γ ⊢[PRAAx] invariant (lift r) (kernel r A G K C y) (K*C) (pairT K (pairT g y)) := by
  have b := lift_inverse r (inverse r p) K C _ hk (left _ _ _ _ _ _ _ a hg)
  have e := (law_at _ _ _ _ _ _ _ a hg).andE₂.andE₂
  unfold invariant invariantRow
  ipra_enter [hi,hj] with [hk,b,e,h] using [subst_cell,subst_kernel,
    SpreadRestriction.subst_inclusion,subst_division,GaussianRationalPermutationSum.subst_contract]
  have u := (image _ _ _ _ _ _ b hi).andE₁
  have v := (image _ _ _ _ _ _ b hj).andE₁
  exact (kernel_at _ _ _ _ _ _ _ _ u v).eqTrans
    ((entry_fixed _ _ _ _ _ _ _ _ _ _ _ hk e h hi hj).eqSymm.eqTrans
      (kernel_at _ _ _ _ _ _ _ _ hi hj).eqSymm)

#print axioms entry_fixed
#print axioms kernel_fixed_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
