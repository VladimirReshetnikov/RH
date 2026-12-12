import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIsometryPairing

/-! The selector of a permutation is an isometry. Its adjoint
is the selector of the inverse, so the known orthonormality
of the inverse rows gives the column identity. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalConjugation (point_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open SpreadRestriction (select subst_select select_at inclusion subst_inclusion orthonormal)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (same subst_same read post pre chain flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadIsometryPairing (identity_of_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_delta (f g : PTm 2) (B z i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g B z) (hi : Γ ⊢[PRAAx] lt i B) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] GaussianRationalFiberVandermonde.delta i (inst2 f j z) ≐ GaussianRationalFiberVandermonde.delta (inst2 g i z) j := by
  have a := inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ hj
  have b := inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ hi
  refine .orE (eq_or_ne i (inst2 f j z)) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans
      (delta_equal _ _ ((congrInst2 g Prf.hyp0 (.eqRefl _)).eqTrans a.wk)).eqSymm
  · refine (delta_unequal _ _ Prf.hyp0).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm
    exact Prf.hyp1.impE (b.wk.wk.eqSymm.eqTrans (congrInst2 f Prf.hyp0 (.eqRefl _)))

theorem selector_adjoint (f g : PTm 2) (B z : PTm n) (h : Γ ⊢[PRAAx] contract f g B z) :
    Γ ⊢[PRAAx] same (adjoint (select f B B z) B B) (select g B B z) B B := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_select,subst_contract,subst_adjoint]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (SpreadRestriction.entry f _ _ _ _ _ hj hi)).eqTrans ?_)
  exact (SpreadGramError.delta_star _ _).eqTrans ((inverse_delta f g _ _ _ _ h hi hj).eqTrans
    (SpreadRestriction.entry g _ _ _ _ _ hi hj).eqSymm)

theorem selector_isometry (f g : PTm 2) (B z : PTm n) (h : Γ ⊢[PRAAx] contract f g B z) :
    Γ ⊢[PRAAx] isometry (select f B B z) B := by
  have a : Γ ⊢[PRAAx] inclusion g f B B z := by
    unfold inclusion
    ipra_enter [hi] with [h] using [subst_contract]
    exact .andI (range_at _ _ _ _ h.andE₂.andE₁ hi) (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ hi)
  have r : Γ ⊢[PRAAx] contract g f B z :=
    .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))
  exact identity_of_same (chain (post (select f B B z) B (selector_adjoint _ _ _ _ h))
    (pre (select g B B z) B (flip (selector_adjoint _ _ _ _ r)))) (orthonormal _ _ _ _ _ a)

#print axioms selector_adjoint
#print axioms selector_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
