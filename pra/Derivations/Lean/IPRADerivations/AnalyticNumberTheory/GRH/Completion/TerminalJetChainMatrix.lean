import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainWeighted

/-! Build the direction matrix used on the series side from the
original matrix and the prescribed row charges. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalPrimeValuation (ratio subst_ratio)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cellValue (M C b c i : PTm n) :=
  multiply (power c (entry C (quo i b))) (entry M i)
ipra_subst cellValue

private def rawMatrix : PTm 5 := cellValue (var 1) (var 2) (var 3) (var 4) (var 0)

def scaleBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) rawMatrix

def rescale (M C b c t : PTm n) := sequence scaleBody t (pairT M (data C b c))
ipra_subst rescale

theorem rescale_at (M C b c t i : PTm n) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry (rescale M C b c t) i ≐ cellValue M C b c i := by
  refine (sequence_decode scaleBody hi).eqTrans ?_
  refine (subst_pairVector_eq (k := 3) rawMatrix i ![M,C,b,c]).eqTrans ?_
  unfold rawMatrix
  rw [subst_cellValue]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem rescale_charged (M C b c t : PTm n) :
    Γ ⊢[PRAAx] charged M (rescale M C b c t) C b c t := by
  unfold charged
  ipra_enter [hi] using [subst_rescale]
  exact rescale_at _ _ _ _ _ _ hi

def newMatrix (M p U a b : PTm n) :=
  rescale M (rowCharges U a) b (ratio p one zero) (a*b)
ipra_subst newMatrix

theorem new_matrix_charged (M p U a b : PTm 1) (y : PTm n) :
    Γ ⊢[PRAAx] charged (inst1 M y) (inst1 (newMatrix M p U a b) y) (rowCharges (inst1 U y) (inst1 a y))
      (inst1 b y) (ratio (inst1 p y) one zero) (inst1 a y*inst1 b y) := by
  unfold inst1
  rw [subst_newMatrix]
  exact rescale_charged _ _ _ _ _

#print axioms rescale_at
#print axioms rescale_charged
#print axioms new_matrix_charged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
