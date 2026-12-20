import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonKernelMean
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianWeightedKernel

/-! # The polynomial mean for the rational Poisson kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalFiniteSum (sum)
open GaussianBalancedRadiusSyntax (coefficient)
open CountedDiskPoissonKernelMean (circle)
open CountedDiskPoissonArithmetic (kernel)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (ξ v : PTm n) : PTm n := embed (kernel (circle ξ) v)
ipra_subst weight

def poissonKernel : WeightedKernel where
  weight := weight
  subst_weight := @subst_weight

def body : PTm 3 := poissonKernel.body
def evaluationBody : PTm 2 := poissonKernel.evaluationBody

theorem evaluation_at (C S v i : PTm n) : Γ ⊢[PRAAx]
    inst2 evaluationBody i (evaluationData C S v) ≐ qmul (weight (entry S i) v) (evaluate C (entry S i)) :=
  poissonKernel.evaluation_at C S v i

def polynomialMean (C S v m : PTm n) : PTm n := poissonKernel.polynomialMean C S v m
def degreeBody : PTm 2 := poissonKernel.degreeBody

theorem degree_at (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    inst2 degreeBody j (degreeData C d S v m) ≐
      qmul (coefficient C d j) (CountedDiskPoissonKernelMean.momentMean S v m j) :=
  poissonKernel.degree_at C d S v m j

/-- Exchange the exact polynomial evaluations with the degree sum on
the same literal rational Poisson sample rows. -/
theorem mean_by_degree (C d S v m : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] polynomialMean C S v m ≐ sum degreeBody (succ d) (degreeData C d S v m) :=
  poissonKernel.mean_by_degree C d S v m h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialMean
