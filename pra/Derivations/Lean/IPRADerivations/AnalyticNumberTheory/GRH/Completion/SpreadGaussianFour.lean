import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionPairing
import IPRADerivations.Foundations.BoundedInductTactic

/-! Sum the four terms in a squared difference with independent
parameter codes. This applies first to a column and then to the
trace, without constructing any auxiliary difference table. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd qzero subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point point_sub)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalL1 (raw_den_positive raw_represents nonnegative_of_representation)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr positive_embed positive_add positive_zero)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gap (a b c d : PTm n) := qsub (qadd a d) (qadd b c)

ipra_subst gap

private theorem square_eq (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub a b) (qsub (point a) (point b)) ≐
      gap (qmul (point a) a) (qmul (point a) b) (qmul (point b) a) (qmul (point b) b) := by
  unfold gap
  ipra_gauss_eq

theorem square (a b : PTm n) :
    Γ ⊢[PRAAx] positive (gap (qmul (point a) a) (qmul (point a) b)
      (qmul (point b) a) (qmul (point b) b)) := by
  have e := GaussianRationalSyntheticDivision.qmul_congr (Γ := Γ) (.eqRefl (qsub a b)) (point_sub a b)
  have hd := raw_den_positive (Γ := Γ) (qsub a b)
  exact positive_congr ((actual_squared_norm (qsub a b)).eqSymm.eqTrans (e.eqTrans (square_eq _ _)))
    (positive_embed _ (nonnegative_of_representation _ _ _ (Common.one_le_mul _ _ hd hd)
      (GaussianRationalMetric.qnormSq_represents _ _ _ hd (raw_represents _))))

private theorem split (a b c d x y z t : PTm n) :
    Γ ⊢[PRAAx] qadd (gap a b c d) (gap x y z t) ≐
      gap (qadd a x) (qadd b y) (qadd c z) (qadd d t) := by
  unfold gap
  ipra_gauss_eq

theorem gap_cancel (a b : PTm n) : Γ ⊢[PRAAx] gap a b b b ≐ qsub a b := by
  unfold gap
  ipra_gauss_eq

theorem sum_gap (a b c d : PTm 2) (x y z t N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ positive (gap
      (inst2 a (var 0) (Syn.shift x)) (inst2 b (var 0) (Syn.shift y))
      (inst2 c (var 0) (Syn.shift z)) (inst2 d (var 0) (Syn.shift t))))) :
    Γ ⊢[PRAAx] positive (gap (sum a N x) (sum b N y) (sum c N z) (sum d N t)) := by
  ipra_binduct_upto N using [subst_positive,subst_gap,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero, GaussianRationalFiniteSum.sum_zero,
      GaussianRationalFiniteSum.sum_zero, GaussianRationalFiniteSum.sum_zero] using [subst_positive,subst_gap]
    exact positive_congr (q := qzero) (by unfold gap; ipra_gauss_eq) positive_zero
  · ipra_step [ih,hj] using [subst_positive,subst_gap,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ, GaussianRationalFiniteSum.sum_succ,
      GaussianRationalFiniteSum.sum_succ, GaussianRationalFiniteSum.sum_succ] using [subst_positive,subst_gap]
    exact positive_congr (split _ _ _ _ _ _ _ _) (positive_add _ _ ih (h.allOpen.wk2.impE hj))

#print axioms square
#print axioms sum_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing
