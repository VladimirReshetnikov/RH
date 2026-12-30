import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeAverages
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! # A relative bound for an approximate Gaussian mean

Compare the sum with the target multiplied by the count. The
approximation error and the terms use the same reference point
but may have different bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (timesCount norm_times_count)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub qnormSq)
open GaussianRationalRelativeTwoTerm (relative_add)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalLE_congr)
open RationalSignedInteger (natCode natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N H E L x y w : PTm n} {f : PTm 2}

theorem uniform_sum (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    relative (inst2 f (var 0) (Syn.shift x)) (Syn.shift H) (Syn.shift L) (Syn.shift y))) :
    Γ ⊢[PRAAx] relative (sum f N x) (N*H) L y := by
  ipra_induct_upto N (le_QF _ _) using [subst_relative,subst_sum,PTm.subst_mul]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,zero_mul] using [subst_relative]
    exact relative_qzero _ _
  · ipra_rw [GaussianRationalFiniteSum.sum_succ,succ_mul] using [subst_relative]
    exact relative_add _ _ _ _ _ _ Prf.hyp1 h.atBoundedStep

theorem pull_count (h : Γ ⊢[PRAAx] relative (timesCount N w) H L y) :
    Γ ⊢[PRAAx] relative w H (N*L) y := by
  let a := natCode (L*L)
  let b := natCode N
  have e : Γ ⊢[PRAAx] RationalArithmetic.multiply (RationalArithmetic.multiply a b) b ≐
      natCode (N*L*(N*L)) :=
    ipra_chain [multiply_congr (natCode_multiply (L*L) N) (.eqRefl b),
      natCode_multiply (L*L*N) N,natCode_congr (by ipra_ring)]
  exact rationalLE_congr (ipra_chain [
    multiply_congr (.eqRefl a) (norm_times_count N w),
    ← multiply_associative a b _,← multiply_associative _ b (qnormSq w),
    multiply_congr e (.eqRefl _)]) (.eqRefl _) h

theorem approximate_mean
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      relative (inst2 f (var 0) (Syn.shift x)) (Syn.shift H) (Syn.shift L) (Syn.shift y)))
    (err : Γ ⊢[PRAAx] relative (qsub (timesCount N w) (sum f N x)) E L y) :
    Γ ⊢[PRAAx] relative w (N*H+E) (N*L) y :=
  pull_count (relative_congr (add_sub_right _ _ (qmul_canonical _ _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (relative_add _ _ _ _ _ _ (uniform_sum terms) err))

#print axioms uniform_sum
#print axioms pull_count
#print axioms approximate_mean

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
