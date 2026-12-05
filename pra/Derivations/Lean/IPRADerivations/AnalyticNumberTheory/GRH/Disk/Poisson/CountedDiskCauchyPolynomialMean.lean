import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonPolynomialMean

/-! # The exact polynomial fold of the finite Cauchy kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalReciprocal (power)
open CountedDiskPoissonGeometricMean (gridData)
open CountedDiskPoissonGeometricError (geometricMean samples sampleCount)
open CountedDiskPoissonPolynomialMean (WeightedKernel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The query data holds the evaluation point and the truncation length. -/
def weight (ξ v : PTm n) : PTm n :=
  CountedDiskCauchyKernel.weight (fstT v) ξ (sndT v)
ipra_subst weight [CountedDiskCauchyKernel.subst_weight]

def cauchyKernel : WeightedKernel where
  weight := weight
  subst_weight := @subst_weight

def actualBody : PTm 2 := cauchyKernel.actualBody

theorem actual_at (S v e i : PTm n) :
    Γ ⊢[PRAAx] inst2 actualBody i (gridData S v e) ≐
      qmul (power (entry S i) e) (weight (entry S i) v) :=
  cauchyKernel.actual_at S v e i

def momentMean (S v m e : PTm n) : PTm n := cauchyKernel.momentMean S v m e

theorem subst_momentMean {m : ℕ} (f : Fin n → PTm m) (S v cnt e : PTm n) :
    Syn.subst f (momentMean S v cnt e) =
      momentMean (Syn.subst f S) (Syn.subst f v) (Syn.subst f cnt) (Syn.subst f e) :=
  cauchyKernel.subst_momentMean f S v cnt e

/-- The columns of the polynomial fold are the original mixed orbit means. -/
theorem moment_geometric (a T w e K : PTm n) :
    Γ ⊢[PRAAx] momentMean (samples a T) (pairT w K) (sampleCount a) e ≐ geometricMean a T w e K := by
  let S := samples a T
  let m := sampleCount a
  have read : Γ ⊢[PRAAx] sum actualBody m (gridData S (pairT w K) e) ≐
      sum CountedDiskPoissonGeometricMean.evaluationBody m (pairT K (gridData S w e)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let U := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let J := Syn.shift K
    let z := entry U (var 0)
    have h : Δ ⊢[PRAAx] weight z (pairT W J) ≐ CountedDiskCauchyKernel.weight W z J := by
      unfold weight
      ipra_congr (CountedDiskCauchyKernel.weight (var 0) (var 1) (var 2) : PTm 3)
        with [fst_pair _ _, .eqRefl _, snd_pair _ _]
    have lhs := (actual_at (Γ := Δ) U (pairT W J) E (var 0)).eqTrans (qmul_congr (.eqRefl _) h)
    have rhs := CountedDiskPoissonGeometricMean.evaluation_at (Γ := Δ) U W E J (var 0)
    simpa only [Δ,U,W,E,J,z,Syn.shift,subst_pairT,CountedDiskPoissonGeometricMean.subst_gridData] using
      lhs.eqTrans rhs.eqSymm
  exact qmul_congr (.eqRefl _) read

abbrev data := @CountedDiskPoissonPolynomialMean.data
abbrev subst_data := @CountedDiskPoissonPolynomialMean.subst_data
def body : PTm 3 := cauchyKernel.body
abbrev evaluationData := @CountedDiskPoissonPolynomialMean.evaluationData
abbrev subst_evaluationData := @CountedDiskPoissonPolynomialMean.subst_evaluationData
def evaluationBody : PTm 2 := cauchyKernel.evaluationBody

theorem evaluation_at (C S v i : PTm n) : Γ ⊢[PRAAx]
    inst2 evaluationBody i (evaluationData C S v) ≐ qmul (weight (entry S i) v) (evaluate C (entry S i)) :=
  cauchyKernel.evaluation_at C S v i

def polynomialMean (C S v m : PTm n) : PTm n := cauchyKernel.polynomialMean C S v m
abbrev degreeData := @CountedDiskPoissonPolynomialMean.degreeData
abbrev subst_degreeData := @CountedDiskPoissonPolynomialMean.subst_degreeData
def degreeBody : PTm 2 := cauchyKernel.degreeBody

theorem degree_at (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    inst2 degreeBody j (degreeData C d S v m) ≐ qmul (coefficient C d j) (momentMean S v m j) :=
  cauchyKernel.degree_at C d S v m j

/-- Exchange the exact polynomial evaluations with the degree sum on
the same literal rational sample rows. -/
theorem mean_by_degree (C d S v m : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] polynomialMean C S v m ≐ sum degreeBody (succ d) (degreeData C d S v m) :=
  cauchyKernel.mean_by_degree C d S v m h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialMean
