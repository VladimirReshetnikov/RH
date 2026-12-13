import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRepeat

/-! Recover the literal block copies, with the original entries
on the diagonal and zero between distinct classes. Both indices
use the same quotient and remainder convention as the samples. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open GaussianRationalFullRowInverse (inverse inverse_identity)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SpreadNeighborRepeatedColumns (copies dual subst_copies)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr)
open GaussianRationalRowIndependence (subst_transpose transpose_lookup transpose_shape)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement agreement_at equalRow subst_coefficientAgreement)
open SpreadOrthogonalProjector (involution adjoint_at)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalConjugation (point_zero)
open GaussianTranslatedNonconstant (recode)
open SpreadNeighborRepeatedColumns (read part subst_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (B k s c : PTm n)

theorem repeated_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (k*c)) (hj : Γ ⊢[PRAAx] lt j (s*c)) :
    Γ ⊢[PRAAx] recode (cell (copies B k s c) i j) ≐ recode (cell (repeatedAdjoint B k s c) i j) := by
  refine (recode_congr (read B k s hi hj)).eqTrans (Prf.eqTrans ?_
    (recode_congr ((adjoint_at _ _ _ _ _ hj hi).eqTrans
      (point_congr (read (adjoint B k s) s k hj hi)))).eqSymm)
  unfold part
  ipra_cases (eq_or_ne (quo i k) (quo j s)) as [e,e] with [hi,hj]
  · have hk := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hi))
    have hs := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hj))
    have a := adjoint_at B k s (rem i k) (rem j s) (div_mod_at hk).andE₂ (div_mod_at hs).andE₂
    refine (recode_congr (sel_one (eqb_of_eq e))).eqTrans (Prf.eqSymm ?_)
    exact (recode_congr ((point_congr ((sel_one (eqb_of_eq e.eqSymm)).eqTrans a)).eqTrans
      (involution _))).eqTrans (recode_eq _ (recode_canonical _))
  · exact (recode_congr (sel_zero (eqb_of_ne e))).eqTrans
      (recode_congr ((point_congr (sel_zero (eqb_of_ne (Order.ne_symm e)))).eqTrans point_zero)).eqSymm

theorem copies_span (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rank (transpose B k s) s k ≐ k) :
    Γ ⊢[PRAAx] rank (transpose (copies B k s c) (k*c) (s*c)) (s*c) (k*c) ≐ k*c := by
  refine (transpose_rank _ _ _ _ ?_).eqTrans (adjoint_span B k s c hk h)
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] using [subst_cell,subst_copies,subst_repeatedAdjoint,subst_recode]
  exact repeated_at _ _ _ _ _ _ hi hj

#print axioms repeated_at
#print axioms copies_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
