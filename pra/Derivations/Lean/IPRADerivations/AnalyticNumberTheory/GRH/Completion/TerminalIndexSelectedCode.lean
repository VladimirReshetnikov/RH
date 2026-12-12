import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexProgramChange

/-! The program for a leading determinant reads exactly the square
of selected entries. Enlarging a table outside that square preserves
the stored determinant and monic remainder, including at rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianPolynomialDeterminant (wordCode)
open RationalPolynomialBuffersGaussianEmbedding (scaled added subst_scaled subst_added)
open RationalPolynomialDeterminantTermsGaussianEmbedding (stage subst_stage stage_zero stage_succ term product_congr)
open RationalPolynomialDeterminantGaussianEmbedding (summand partialDeterminant determinant
  subst_partialDeterminant prefix_zero prefix_succ)
open TerminalIndexedMatrix (same get subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factors (A B k d w j : PTm n) (h : Γ ⊢[PRAAx] same A B k)
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] stage A k d w j ≐ stage B k d w j := by
  ipra_induct_upto j using [subst_stage]
  · exact (stage_zero _ _ _ _).eqTrans (stage_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [h,hj] using [subst_same,subst_stage]
    ipra_scope i sh Δ shifting [k,w]
    have hk := le_trans hi hj
    have e := get h (digit_bound k' w' i hk) hk
    exact (stage_succ _ _ _ _ _).eqTrans ((product_congr ih e (.eqRefl _) (.eqRefl _)).eqTrans
      (stage_succ _ _ _ _ _).eqSymm)

private theorem summands (A B k d j : PTm n) (h : Γ ⊢[PRAAx] same A B k) :
    Γ ⊢[PRAAx] summand A k d j ≐ summand B k d j := by
  unfold summand term
  ipra_rw [factors A B k d (wordCode k j) k h (le_refl _)] using [subst_scaled]

private theorem partials (A B k d t : PTm n) (h : Γ ⊢[PRAAx] same A B k) :
    Γ ⊢[PRAAx] partialDeterminant A k d t ≐ partialDeterminant B k d t := by
  ipra_induct_upto t using [subst_partialDeterminant]
  · exact (prefix_zero _ _ _).eqTrans (prefix_zero _ _ _).eqSymm
  · ipra_step [ih,_hi] with [h] using [subst_same,subst_partialDeterminant]
    refine (prefix_succ _ _ _ _).eqTrans (Prf.eqTrans ?_ (prefix_succ _ _ _ _).eqSymm)
    ipra_congr (added (var 0) (var 1) (var 2) : PTm 3)
      with [ih,summands _ _ _ _ _ h,.eqRefl _] using [subst_added]

theorem determinant_code (A B k d : PTm n) (h : Γ ⊢[PRAAx] same A B k) :
    Γ ⊢[PRAAx] determinant A k d ≐ determinant B k d := partials _ _ _ _ _ h

theorem reduced_code (F m A B k d : PTm n) (h : Γ ⊢[PRAAx] same A B k) :
    Γ ⊢[PRAAx] TerminalCrossScalar.scalar F m A k d ≐ TerminalCrossScalar.scalar F m B k d := by
  unfold TerminalCrossScalar.scalar TerminalCrossScalar.data
  ipra_rw [determinant_code A B k d h] using [TerminalCrossScalar.subst_rows,
    RationalPolynomialMonicHornerReductionGaussianEmbedding.subst_remainder]

#print axioms determinant_code
#print axioms reduced_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
