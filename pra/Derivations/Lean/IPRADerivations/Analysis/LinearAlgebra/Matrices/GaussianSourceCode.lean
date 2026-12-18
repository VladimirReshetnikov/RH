import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Exact cancellation of scale changes on Gaussian tables

Each multiplication emits a normalized rational code. Thus the two
scaled tables have identical entries even if the original table or
the scalars were supplied with unreduced fractions. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open GaussianMatrixEnergy (assemble_at subst_assemble imaginary imaginary_at subst_imaginary)
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (reciprocal subst_reciprocal multiply_reciprocal_left
  multiply_one_left multiply_recode_right)
open RationalGaussianProduct (project project_at subst_project)
open RationalLocalInversion (scaleMat_at subst_scaleMat)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalTableExt (sameCells sameList table_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c N s i j : PTm n}

ipra_subst normalizedSource [subst_assemble,subst_project,subst_imaginary,subst_scaleMat]

theorem normalized_at (t W : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (normalizedSource t W N s) i j ≐
      pairT (multiply t (fstT (cell W i j))) (multiply t (sndT (cell W i j))) := by
  refine (assemble_at _ _ hi hj).eqTrans (Common.congrPairT ?_ ?_)
  · exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_congr (.eqRefl _) (project_at W hi hj))
  · exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_congr (.eqRefl _) (imaginary_at W hi hj))

private theorem compensate (t x : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] multiply (multiply t (reciprocal c)) (multiply c x) ≐ multiply t x := by
  have e := (multiply_associative (reciprocal c) c x).eqSymm.eqTrans
    ((multiply_congr (multiply_reciprocal_left c hc) (.eqRefl _)).eqTrans (multiply_one_left x))
  exact (multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) e).eqTrans (multiply_recode_right t x))

theorem normalized_twice_at (t W : PTm n) (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (normalizedSource (multiply t (reciprocal c)) (normalizedSource c W N s) N s) i j ≐
      cell (normalizedSource t W N s) i j := by
  have e := normalized_at c W hi hj
  refine (normalized_at _ _ hi hj).eqTrans (Prf.eqTrans (Common.congrPairT ?_ ?_)
    (normalized_at t W hi hj).eqSymm)
  · exact (multiply_congr (.eqRefl _) ((congrFst e).eqTrans (fst_pair _ _))).eqTrans (compensate t _ hc)
  · exact (multiply_congr (.eqRefl _) ((congrSnd e).eqTrans (snd_pair _ _))).eqTrans (compensate t _ hc)

theorem normalized_compensate (t W N s : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] normalizedSource (multiply t (reciprocal c)) (normalizedSource c W N s) N s ≐
      normalizedSource t W N s := by
  have e : Γ ⊢[PRAAx] sameCells
      (normalizedSource (multiply t (reciprocal c)) (normalizedSource c W N s) N s)
      (normalizedSource t W N s) N s := by
    unfold sameCells sameList
    ipra_enter [hi,hj] with [hc] using [subst_normalizedSource,subst_multiply,subst_reciprocal,subst_nonzero]
    exact normalized_twice_at _ _ hc hi hj
  exact table_ext _ _ _ _ _ _ e

#print axioms normalized_at
#print axioms normalized_compensate

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span
