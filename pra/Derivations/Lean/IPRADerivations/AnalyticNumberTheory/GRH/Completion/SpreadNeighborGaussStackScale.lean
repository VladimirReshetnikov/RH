import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.BezoutCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackPair
import IPRADerivations.Foundations.RadixInsert

/-! Scaling a packed probe modulo q scales its contraction
against the full frequency matrix. Only digits below the
ambient dimension enter the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Foundations.RadixInsert (digit_zero)
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open PowerResidue (bC bS bT)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SpreadNeighborAdjugate (adjugate subst_adjugate)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

namespace Stack

namespace BezoutWord

theorem forward_zero (T : PTm 2) (q d f b z j : PTm n) :
    Γ ⊢[PRAAx] Doubled.forward T q d f b zero z j ≐ zero := by
  refine (forward T q d f b zero z j).eqSymm.eqTrans ?_
  apply sum_zero_of_bounded
  ipra_enter [_hk] using [subst_bundle]
  ipra_rw [column,digit_zero,zero_mul]

theorem scale (T : PTm 2) (q d f b a v z j : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (Doubled.forward T q d f b (vector q d a zero v) z j) q ≐
      rem (a*Doubled.forward T q d f b v z j) q := by
  refine (congrAp2 remF (forward T q d f b (vector q d a zero v) z j).eqSymm
    (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _)
    (forward T q d f b v z j)) (.eqRefl _)))
  apply scaled_sum _ _ _ _ _ _ _ hq
  ipra_enter [hk] with [hq] using [subst_vector,subst_bundle]
  ipra_rw [column,column,vector_digit _ _ _ _ _ _ hq hk]
  unfold move
  ipra_rw [digit_zero,zero_add]
  have p := Common.pos_of_two_le hq
  exact (rem_mul_congr p (rem_rem' _ p) (.eqRefl _)).eqTrans
    (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

#print axioms forward_zero

end BezoutWord

end Stack

end Cofactor

#print axioms Cofactor.Stack.BezoutWord.scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
