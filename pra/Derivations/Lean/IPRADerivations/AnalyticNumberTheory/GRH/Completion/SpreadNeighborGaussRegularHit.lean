import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularAxis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularDual

/-! The exact p²·1 target has a simultaneous residue solution
at every modulus. This in particular supplies the requirement at
conductor two, where the polar matrix gives no rank information. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborBox (base subst_base vector subst_vector edge subst_edge
  dotBody dot_at outerBody outer_at quadratic subst_quadratic residue_body_at subst_packing)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

theorem corner (A : Structure) (D F : PTm 1) (ℓ z : PTm n) (h : Γ ⊢[PRAAx] fits D F z) :
    Γ ⊢[PRAAx] cell (trace (forms A D F) ℓ z) zero zero ≐ signed (eqb ℓ zero) zero := by
  have hm : Γ ⊢[PRAAx] lt zero (count (inst1 F z)) := count_pos _
  have hj := le_trans hm (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h.andE₁))
  refine (cell_at A D F ℓ z _ _ (positive h) (positive h)).eqTrans
    ((first_entry A _ _ _ _ _ _ h.andE₁ hm hj).eqTrans ?_)
  ipra_rw [quo_zero,rem_zero,eqb_of_eq (.eqRefl zero),Common.mul_one_right] using [subst_signed]

theorem residue_solution (A : Structure) (D F P : PTm 1) (ℓ z q : PTm n)
    (h : Γ ⊢[PRAAx] fits D F z) (hq : Γ ⊢[PRAAx] le one q) :
    let d := inst1 D z
    let p := inst1 P z
    Γ ⊢[PRAAx] rem (quadratic (trace (forms A D F) ℓ z) d p q (witness d p)) q ≐
      rem (residue (inst2 (targets P) ℓ z) q) q := by
  dsimp only
  rw [target_at]
  refine (evaluate _ _ _ _ hq (positive h)).eqTrans (Prf.eqTrans ?_
    (Rank.Cofactor.natural _ _ hq).andE₂.eqSymm)
  ipra_rw [corner A D F ℓ z h] using [subst_residue]
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_mul_congr pos
    (Rank.Cofactor.natural _ _ hq).andE₂ (.eqRefl _))).eqTrans
      (congrAp2 remF (by ipra_ring) (.eqRefl _))

theorem hit (A : Structure) (D F K P : PTm 1) (z q : PTm n)
    (h : Γ ⊢[PRAAx] fits D F z) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] hitAt (data A D F K P) q (inst1 P z) (witness (inst1 D z) (inst1 P z)) z := by
  unfold hitAt
  apply sum_zero_of_bounded
  ipra_enter [_hl] with [hq,h] using [subst_inst1,subst_packing,subst_witness,subst_fits]
  refine (residue_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  exact SpreadNeighborShellCheck.matched (residue_solution A D F P _ _ _ h hq)

end Regular

#print axioms Regular.hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
