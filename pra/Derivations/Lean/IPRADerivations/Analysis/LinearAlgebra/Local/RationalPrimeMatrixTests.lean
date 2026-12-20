import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Entrywise prime tests on rational matrices. Both indices are bounded,
so term instances suffice at any point of a PRA model. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalPrimeMatrixTests

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integral)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)

variable {n : ℕ} {M : PRAModel} {x : M.V}

/-- An entry passes when its numerator absorbs the denominator valuation and
the additional exponent `b`, after allowing credit `a`. -/
def price (p a b x : PTm n) :=
  dvd (pw p (monus (val p (denominatorOf x) + b) a)) (zabs (numeratorOf x))

def line (p a b U m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ price (Syn.shift p) (Syn.shift a) (Syn.shift b)
    (cell (Syn.shift U) (Syn.shift i) (var 0)))

def paid (p a b U m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ line (Syn.shift p) (Syn.shift a) (Syn.shift b)
    (Syn.shift U) (Syn.shift m) (var 0))

ipra_subst price [dvd, subst_val, numeratorOf]
ipra_subst line [subst_price,Syn.shift_subst,Syn.subst_shift]
ipra_subst paid [subst_line,Syn.shift_subst,Syn.subst_shift]

def prices (Ω : Set (Fm PTm 1)) (p a b U m : PTm 1) :=
  ∀ i j : PTm 1, lt i m ∈ Ω → lt j m ∈ Ω → price p a b (cell U i j) ∈ Ω

theorem prices_iff (p a b U m : PTm 1) :
    paid p a b U m ∈ theory M x ↔ prices (theory M x) p a b U m := by
  rw [paid, line, bounded_pair_iff M x]
  case q => exact trivial
  simp only [subst_price, subst_cell, Syn.subst_var, Syn.up_zero, Syn.inst_zero,
    Syn.subst_up_shift, Syn.subst_inst_shift]
  exact Iff.rfl

def pole (Ω : Set (Fm PTm 1)) (p A m : PTm 1) :=
  ∃ i j : PTm 1, lt i m ∈ Ω ∧ lt j m ∈ Ω ∧ dvd p (denominatorOf (cell A i j)) ∈ Ω

theorem integral_iff (p A m : PTm 1) :
    integralMatrix p A m ∈ theory M x ↔ ¬ pole (theory M x) p A m := by
  rw [integralMatrix, integralRow, bounded_pair_iff M x]
  case q => exact ⟨trivial, trivial⟩
  simp only [subst_integral, subst_cell, Syn.subst_var, Syn.up_zero, Syn.inst_zero,
    Syn.subst_up_shift, Syn.subst_inst_shift]
  exact ⟨fun h ⟨i,j,hi,hj,d⟩ => h i j hi hj d,
    fun h i j hi hj d => h ⟨i,j,hi,hj,d⟩⟩

#print axioms prices_iff
#print axioms integral_iff

end LeanProofs.IPRA.Analysis.RationalPrimeMatrixTests
