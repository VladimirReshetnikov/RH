import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicJet

/-! Assemble the individual reductions in a generated model.

The input exponent A is given by f at each row. The two local tables
Y and E can be chosen separately for each row. No uniform choice
function for these two witnesses occurs in the hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

variable {M : PRAModel} {x : M.V}

def curveInputs (s : CurveBranch) (Ω : Set (Fm PTm 1)) (f : PTm 2)
    (q D p I F R S d L U W C X y : PTm 1) : Prop :=
  ∀ h : PTm 1, lt h W ∈ Ω → ∃ Y E : PTm 1,
    curveRow s q D p I F R S d L U h C X Y E (inst2 f h y) ∈ Ω

theorem shrink_of_curve_inputs (s : CurveBranch) (gen : Generated M x) (f : PTm 2)
    (q D p I F R S d L U W C X y t : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x) (hR : lt R (pw p F) ∈ theory M x)
    (hT : le (succ t) d ∈ theory M x) (cut : lt d (pw p (succ t)) ∈ theory M x)
    (valid : s.guard p ∈ theory M x)
    (data : curveInputs s (theory M x) f q D p I F R S d L U W C X y) :
    shrinkInputs f q D p I F R S d L (s.gaps t) (s.table p F R S t C X) (s.count t) U W y
      ∈ theory M x := by
  unfold shrinkInputs
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_shrinkInput,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro h hh
  obtain ⟨Y,E,eqn⟩ := data h hh
  have ctx := prepend hp (prepend hF (prepend hR (prepend hT (prepend cut (prepend valid
    (prepend eqn (by simp [Uses] : Uses (theory M x) [])))))))
  exact close (maximal M x) ctx (shrink_of_curve_row s q D p I F R S d L U h C X Y E (inst2 f h y) t
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5) (item ctx 6))

#print axioms shrink_of_curve_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
