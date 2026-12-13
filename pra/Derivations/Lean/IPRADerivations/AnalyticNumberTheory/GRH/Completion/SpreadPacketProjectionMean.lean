import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionTailTest

/-! Sum a uniform Gaussian rational upper bound. The positivity statement is proved for every prefix of the actual finite sum, including the empty prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum sum_canonical)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr positive_add positive_zero)
open SpreadGramError (sub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine (x y a b : PTm n)
    (u : Γ ⊢[PRAAx] positive (qsub x y)) (v : Γ ⊢[PRAAx] positive (qsub a b)) :
    Γ ⊢[PRAAx] positive (qsub (qadd x a) (qadd y b)) :=
  positive_congr (by ipra_gauss_eq) (positive_add _ _ u v)

theorem uniform (t : PTm 2) (N x u : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      positive (qsub (Syn.shift u) (inst2 t (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] positive (qsub (qmul (naturalPoint N) u) (sum t N x)) := by
  refine positive_congr (sub_congr ((constant_sum u N).eqTrans (natScale_as_product N u)) (.eqRefl _)) ?_
  ipra_binduct_upto N
    using [subst_positive,subst_qsub,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,GaussianRationalFiniteSum.sum_zero]
      using [subst_positive,subst_qsub]
    exact positive_congr (by ipra_gauss_eq) positive_zero
  · ipra_step [ih,hi] using [subst_positive,subst_qsub,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,GaussianRationalFiniteSum.sum_succ]
      using [subst_positive,subst_qsub]
    exact combine _ _ _ _ ih (h.allOpen.wk2.impE hi)

theorem price_trans {x y z : PTm n}
    (a : Γ ⊢[PRAAx] positive (qsub x y)) (b : Γ ⊢[PRAAx] positive (qsub y z)) :
    Γ ⊢[PRAAx] positive (qsub x z) :=
  positive_congr (by ipra_gauss_eq) (positive_add _ _ a b)

#print axioms uniform
#print axioms price_trans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
