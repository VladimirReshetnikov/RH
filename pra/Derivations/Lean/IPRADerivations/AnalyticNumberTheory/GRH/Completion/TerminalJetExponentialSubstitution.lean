import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialEvaluation

/-! Finite substitutions into a polynomial of one variable, with
arbitrary polynomial direction Y. Sparse Y may encode a linear direction
after indexing its variables by powers of a radix. The output is stored
only through degree B. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_sum integralTerms)
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialBuffersGaussianEmbedding (padded subst_padded)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def subTerm (P Y N k i : PTm n) :=
  multiply (entry P i) (padded (power Y N i) (succ (i*N)) k)
ipra_subst subTerm

private def rawTerm : PTm 5 := subTerm (var 1) (var 2) (var 3) (var 4) (var 0)
def termBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) rawTerm

def subData (P Y N k : PTm n) := pairT P (pairT Y (pairT N k))
ipra_subst subData

theorem term_at (P Y N k i : PTm n) :
    Γ ⊢[PRAAx] inst2 termBody i (subData P Y N k) ≐ subTerm P Y N k i := by
  refine (subst_pairVector_eq (k := 3) rawTerm i ![P,Y,N,k]).eqTrans ?_
  unfold rawTerm
  rw [subst_subTerm]
  simp only [Syn.subst_var]
  exact .eqRefl _

def subCoeff (P Y M N k : PTm n) :=
  RationalFiniteSum.sum termBody M (subData P Y N k)
ipra_subst subCoeff

theorem subCoeff_integral (p P Y M N k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] coefficients p P M)
    (b : Γ ⊢[PRAAx] coefficients p Y (succ N)) :
    Γ ⊢[PRAAx] integral p (subCoeff P Y M N k) := by
  unfold subCoeff
  refine integral_sum _ _ _ _ hp ?_
  unfold integralTerms
  ipra_enter [hi] with [hp,a,b] using [Fermat.subst_prime,subst_coefficients,subst_subData]
  exact integral_congr _ (term_at _ _ _ _ _) (integral_multiply _ _ _ hp
    (read _ _ _ _ a hi) (padded_integral _ _ _ _ hp (integral_power _ _ _ _ hp b)))

private def rawCoeff : PTm 5 := subCoeff (var 1) (var 2) (var 3) (var 4) (var 0)
def coeffBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) rawCoeff

def substitute (P Y M N B : PTm n) := sequence coeffBody (succ B) (subData P Y M N)
ipra_subst substitute

theorem substitute_at (P Y M N B k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ B)) :
    Γ ⊢[PRAAx] entry (substitute P Y M N B) k ≐ subCoeff P Y M N k := by
  refine (sequence_decode coeffBody hk).eqTrans ?_
  refine (subst_pairVector_eq (k := 3) rawCoeff k ![P,Y,M,N]).eqTrans ?_
  unfold rawCoeff
  rw [subst_subCoeff]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem substitute_integral (p P Y M N B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] coefficients p P M)
    (b : Γ ⊢[PRAAx] coefficients p Y (succ N)) :
    Γ ⊢[PRAAx] coefficients p (substitute P Y M N B) (succ B) := by
  unfold coefficients
  ipra_enter [hi] with [hp,a,b] using [Fermat.subst_prime,subst_coefficients,subst_substitute]
  exact integral_congr _ (substitute_at _ _ _ _ _ _ hi) (subCoeff_integral _ _ _ _ _ _ hp a b)

#print axioms term_at
#print axioms subCoeff_integral
#print axioms substitute_at
#print axioms substitute_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
