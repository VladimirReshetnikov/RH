import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDiskReadback

/-! A single polynomial for a finite Laplace window. The moment
columns are formed once from the node programs and then recentered
at the chart image of 1. At every physical point s = z − r₀ the
table evaluates the original node sum with exponential argument
(1 − s)v, truncated through degree d. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLaplaceWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChartDictionaryAffine (chartTable chart_evaluation chart_length)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length evaluate_at)
open PrimeRemainderPositiveLaplaceDiskReadback (liftedWeight displacedArgument exact_complex_quadrature)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shifted_entry)
open private relative_weight_at relative_argument_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDiskReadback

variable {n : ℕ} {Γ : List (Fm PTm n)} (weight argument : PTm 2)

def polynomial (d N x r0 : PTm n) :=
  chartTable (buffer weight argument d N x) d (qadd r0 qone) (qnegative qone)

def body := shiftedBody (liftedWeight weight) (displacedArgument argument)

def data (d x r0 z : PTm n) := pairT (succ d) (pairT (qsub qone (qsub z r0)) x)

def value (N d x r0 z : PTm n) := sum (body weight argument) N (data d x r0 z)

ipra_subst polynomial
ipra_subst data
ipra_subst value

theorem polynomial_length (d N x r0 : PTm n) :
    Γ ⊢[PRAAx] length (polynomial weight argument d N x r0) ≐ succ d :=
  chart_length _ _ _ _

theorem row_at (i d x r0 z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body weight argument) i (data d x r0 z) ≐
      qmul (inst2 weight i x) (sum scalarBody (succ d)
        (qmul (qsub qone (qsub z r0)) (inst2 argument i x))) :=
  (shifted_entry _ _ i _ _).eqTrans (qmul_congr (relative_weight_at _ _ _ _)
    (sum_index_congr _ (.eqRefl _) (relative_argument_at _ _ _ _)))

theorem evaluation (d N x r0 z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial weight argument d N x r0) z ≐
      value weight argument N d x r0 z := by
  have arg : Γ ⊢[PRAAx] qadd (qadd r0 qone) (qmul (qnegative qone) z) ≐
      qsub qone (qsub z r0) := by ipra_gauss_eq
  exact (chart_evaluation _ _ _ _ _ (buffer_length weight argument d N x)).eqTrans
    ((evaluate_congr (.eqRefl _) arg).eqTrans
      ((evaluate_at _ _ _ _ _ _).eqTrans (exact_complex_quadrature _ _ _ _ _ _).eqSymm))

#print axioms polynomial_length
#print axioms row_at
#print axioms evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourLaplaceWindow
