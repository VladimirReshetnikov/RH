import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidualFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveInputs

/-! Read the factor equations and the bounds on the arguments at a generator.

The curve witnesses may depend on the index. All high-precision
factors are evaluated at the same arguments as the curve equations. -/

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

theorem word_orders_of_curve_inputs (s : CurveBranch) (gen : Generated M x) (f : PTm 2)
    (q D p I F R S d L U W C X y : PTm 1)
    (rows : curveInputs s (theory M x) f q D p I F R S d L U W C X y) :
    wordOrders f q D d L (FiniteSeries.wordBlock d L * two) W y ∈ theory M x := by
  unfold wordOrders
  dsimp only
  rw [all_iff gen]
  simp only [Fm.subst_imp,Fm.subst_and,subst_lt,subst_jetSupport,subst_jetVanish,
    subst_wordLength,subst_pairT,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro i hi
  obtain ⟨Y,E,row⟩ := rows i hi
  have ctx := prepend row (by simp [Uses] : Uses (theory M x) [])
  have r := item ctx 0
  exact close (maximal M x) ctx (.andI r.andE₁ r.andE₂.andE₁)

def factorInputs (Ω : Set (Fm PTm 1)) (h f g : PTm 2) (p k F R S X d L H z u y : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i H ∈ Ω →
    (inst2 h i z ≐ clearedProduct p k F R S X d L (inst2 g i y) (inst2 f i u) (quo d two)) ∈ Ω

theorem matches_of_factor_inputs (gen : Generated M x) (h f g : PTm 2)
    (p k F R S X d L H z u y : PTm 1)
    (eqs : factorInputs (theory M x) h f g p k F R S X d L H z u y) :
    factorMatches h f g p k F R S X d L H z u y ∈ theory M x := by
  unfold factorMatches
  rw [all_iff gen]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_clearedProduct,subst_inst2,
    quo,subst_ap2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,two,one,PTm.subst_succ,PTm.subst_zero]
  intro i hi
  exact eqs i hi

#print axioms word_orders_of_curve_inputs
#print axioms matches_of_factor_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
