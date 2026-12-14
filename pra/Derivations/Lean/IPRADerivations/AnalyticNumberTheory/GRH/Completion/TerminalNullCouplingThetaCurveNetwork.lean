import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDigits

/-! Choose the gaps and coefficient table of the cyclotomic network.

Both branches use the least digit count for positive d. The form
matrix, the weight table and the digit cutoff are fixed before the
individual witnesses for the parameter and exponent are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveEdges (s : CurveBranch) (a : FamilyNetwork n) (d : PTm n) : FamilyNetwork n :=
  let t := curveLast a.p d
  { a with edges := s.gaps t, r := s.count t }

def curveNetwork (s : CurveBranch) (a : FamilyNetwork n) (H d : PTm n) :=
  cyclotomicNetwork (curveEdges s a d) H

def curveWeights (s : CurveBranch) (p H I d S C X : PTm n) :=
  let F := paddedDegree p H I
  s.table p F (polynomial p F) S (curveLast p d) C X

variable {M : PRAModel} {x : M.V}

def curveRows (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2) (a : FamilyNetwork 1)
    (H b D I d S C X B k y : PTm 1) : Prop :=
  let z := curveNetwork s a H d
  let F := paddedDegree a.p H I
  let U := fieldForms a.p I S H z.Q b a.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
  curveInputs s Ω f (pw a.p (d+d)) D a.p I F (polynomial a.p F) S d (volume z.Q b a.m)
    U ((b*a.m)*H) C X y

theorem cyclotomic_inputs_of_curve (s : CurveBranch) (gen : Generated M x)
    (f : PTm 2) (a : FamilyNetwork 1) (H b D I d S C X c B k y : PTm 1)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (hd : le one d ∈ theory M x) (hi : le one I ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d S C X B k y) :
    cyclotomicInputs f (curveEdges s a d) H b D I d S (curveWeights s a.p H I d S C X) B k y
      ∈ theory M x := by
  have ctx := prepend hp (prepend hd (prepend hi (prepend sq (prepend hB
    (by simp [Uses] : Uses (theory M x) [])))))
  have prime := item ctx 0
  have period := period_of_square _ _ _ _ prime (item ctx 3) (item ctx 4)
  have deg := WordField.padded_degree_of_unit prime period.andE₁ period.andE₂ (item ctx 2)
  have hF := le_trans (item ctx 2) deg.andE₁
  have last := (curve_digits a.p d prime (item ctx 1)).andE₂
  exact shrink_of_curve_inputs s gen f _ _ _ _ _ _ _ _ _ _ _ C X y (curveLast a.p d)
    hp (close (maximal M x) ctx hF) (close (maximal M x) ctx (field_fits _ _ prime))
    (close (maximal M x) ctx last.andE₁) (close (maximal M x) ctx last.andE₂) valid rows

#print axioms cyclotomic_inputs_of_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
