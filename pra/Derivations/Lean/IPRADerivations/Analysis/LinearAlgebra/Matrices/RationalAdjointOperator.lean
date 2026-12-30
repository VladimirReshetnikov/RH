import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressionEnergy

/-! # A shared operator bound for a map and its metric adjoint

For y = B* v, apply metric Cauchy–Schwarz to B y and v.
The cross term is exactly the squared norm of y. Cancelling it
when nonzero gives the same bound for the adjoint and then a
squared bound for B B*. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra

open LeanProofs.IPRA.Order (zero_lt_one)
open RationalAlgebra (multiply_associative multiply_monotone_right)
open RationalArgmin (rationalEq rationalLE rationalLE_congr transitive subst_rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm rationalEq_of_eq multiply_rationalEq_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalLiftChainExchange (metricGram_right_factor metricGram_scale_metric metricGram_scale_basis)
open RationalLoewnerAndFischer (loewnerLe_scaleMat loewnerLe_metricGram loewnerLe_congr_matEq
  loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint rectMetricAdjoint_pair)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalOrderLaws (positive_of_nonzero_nonneg cancel_positive_rationalLE product_nonneg
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left sq_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe loewnerLe_at subst_loewnerLe quadForm_metricGram
  quadForm_scaleMat)
open RationalPositiveDefiniteInverse (bilinearForm quadForm subst_quadForm quadForm_nonneg
  metric_cauchy_schwarz)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H B m s t : PTm n}

theorem adjoint_operator_at (v : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) (scaleMat t H s s) s) :
    let y := matMul (rectMetricAdjoint G H B m s) v s m one
    Γ ⊢[PRAAx] rationalLE (quadForm H y s) (multiply t (quadForm G v m)) := by
  intro y
  let z := matMul B y m s one
  let q := quadForm H y s
  let g := quadForm G v m
  have pair : Γ ⊢[PRAAx] rationalEq (bilinearForm G z v m) q := by
    unfold q quadForm bilinearForm z
    refine matEq_at ?_ zero_lt_one zero_lt_one
    have adj := rectMetricAdjoint_pair G H B m s (symmetric_positive_nonzero H s hs hp)
    unfold y
    ipra_mat_expr [matEq_symm adj]
  have cs := metric_cauchy_schwarz G z v m gs gp
  have byMap := rationalLE_of_rationalEq (quadForm_metricGram G B y m s)
    (quadForm_scaleMat t H y s) (loewnerLe_at bound)
  have sq : Γ ⊢[PRAAx] rationalLE (multiply q q) (multiply q (multiply t g)) := by
    have rearrange := (multiply_associative (Γ := Γ) t q g).eqTrans (multiply_interchange t q g)
    exact rationalLE_congr (multiply_rationalEq_congr pair pair) rearrange
      (transitive cs.andE₂.andE₂
        (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero cs.andE₂.andE₁) byMap))
  have hq := quadForm_nonneg H y s hs hp
  have rhs := product_nonneg ht cs.andE₂.andE₁
  ipra_rcases nonzero_or_rationalEq_zero q as nz | zeroQ with [sq,hq,rhs]
  · exact cancel_positive_rationalLE (positive_of_nonzero_nonneg nz hq) sq
  · exact rationalLE_of_rationalEq_left (rationalEq_symm zeroQ) rhs

theorem adjoint_operator
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) (scaleMat t H s s) s) :
    Γ ⊢[PRAAx] loewnerLe (metricGram H (rectMetricAdjoint G H B m s) s m) (scaleMat t G m m) m := by
  unfold loewnerLe
  ipra_enter [] with [gs,gp,hs,hp,ht,bound] using [subst_symmetric,subst_positivePivots,
    subst_rationalLE,subst_scalarZero,subst_loewnerLe,subst_metricGram,subst_rectMetricAdjoint,
    subst_scaleMat,subst_quadForm]
  exact rationalLE_of_rationalEq (rationalEq_symm (quadForm_metricGram _ _ _ _ _))
    (rationalEq_symm (quadForm_scaleMat _ _ _ _)) (adjoint_operator_at (var 0) gs gp hs hp ht bound)

theorem energy_operator
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) (scaleMat t H s s) s) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (energy G H B m s) m m)
      (scaleMat (multiply t t) G m m) m := by
  let D := rectMetricAdjoint G H B m s
  have first := loewnerLe_metricGram _ _ D s m bound
  have second := loewnerLe_scaleMat t _ _ m ht (adjoint_operator gs gp hs hp ht bound)
  exact loewnerLe_trans
    (loewnerLe_congr_matEq (matEq_symm (metricGram_right_factor G B D m s m))
      (metricGram_scale_metric t H D s m) first)
    (loewnerLe_congr_matEq (matEq_refl _ _ _) (scaleMat_scaleMat t t G m m) second)

theorem scaled_energy_operator (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (ht : Γ ⊢[PRAAx] rationalLE scalarZero t)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m s) (scaleMat t H s s) s) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (scaleMat c (energy G H B m s) m m) m m)
      (scaleMat (multiply (multiply c t) (multiply c t)) G m m) m := by
  have op := loewnerLe_scaleMat _ _ _ _ (sq_nonneg c) (energy_operator gs gp hs hp ht bound)
  exact loewnerLe_congr_matEq (matEq_symm (metricGram_scale_basis _ _ _ _ _))
    (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_of_eq (multiply_shuffle c c t t)) (matEq_refl _ _ _))) op

#print axioms adjoint_operator_at
#print axioms adjoint_operator
#print axioms energy_operator
#print axioms scaled_energy_operator

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
