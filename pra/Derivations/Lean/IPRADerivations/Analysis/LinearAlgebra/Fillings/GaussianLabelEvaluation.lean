import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Core.EvalTactics

/-! Evaluate labelled square matrices and products of their determinants
at arbitrary Gaussian rational values. The label alphabet and the
heights of the columns can vary independently. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalFiniteProduct (qprod subst_qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluationBody : PTm 3 :=
  entry (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def evaluation (w A h : PTm n) :=
  table evaluationBody h h (pairT w A)
ipra_subst evaluation

theorem evaluation_at (w A h i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] cell (evaluation w A h) i k ≐ entry w (cell A i k) := by
  refine (table_lookup evaluationBody _ _ _ _ _ hi hk).eqTrans ?_
  ipra_eval [evaluationBody,subst_entry,subst_cell]

def weightBody : PTm 2 :=
  cell (fstT (var 1)) (sndT (sndT (var 1))) (entry (fstT (sndT (var 1))) (var 0))

theorem weight_at (C V i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT C V) ≐ cell C (sndT V) (entry (fstT V) i) := by
  ipra_eval [weightBody,subst_cell,subst_entry]

def weightProduct (C V : PTm n) := qprod weightBody (sndT V) (pairT C V)
ipra_subst weightProduct

def columnValue (w P : PTm n) :=
  scalarDet (evaluation w (fstT P) (sndT P)) (sndT P)
ipra_subst columnValue

def evaluateBody : PTm 2 :=
  columnValue (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def fillingValue (w F r : PTm n) :=
  qprod evaluateBody r (pairT w F)
ipra_subst fillingValue

theorem evaluate_at (w F j : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluateBody j (pairT w F) ≐ columnValue w (entry F j) := by
  ipra_eval [evaluateBody,subst_columnValue,subst_entry]

#print axioms evaluation_at
#print axioms weight_at
#print axioms evaluate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
