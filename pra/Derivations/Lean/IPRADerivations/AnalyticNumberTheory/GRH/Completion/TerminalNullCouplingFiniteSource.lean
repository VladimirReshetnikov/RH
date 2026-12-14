import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingResidueEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNaturalRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPlannedSource

/-! A solution of the natural congruences gives the original source approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume degreeWord subst_degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def clearedTarget (p d : PTm 1) (G : PTm 2) (j : PTm 1) :=
  multiply (natCode (pw p d)) (inst2 G j (var 0))

/-- For fixed term shapes the unknowns are natural scalars below p^d.
The same scalars must solve the congruence at every degree-d word. -/
def finiteSource (Ω : Set (Fm PTm 1)) (b D d : PTm 1) (G : PTm 2) : Prop :=
  ∃ s : SourcePlan, s.natural.fits a b d ∈ Ω ∧ s.small a.p d ∈ Ω ∧
    ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ Ω →
      residueEquation a.p d (clearedTarget a.p d G j) (s.rowSum a b D d j) ∈ Ω

theorem planned_of_finite (b D d : PTm 1) (G : PTm 2) (g : Generated M x)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (h : finiteSource a (theory M x) b D d G) :
    plannedSource a (theory M x) b D d G := by
  obtain ⟨s,ok,_,rows⟩ := h
  refine ⟨s.natural,ok,?_⟩
  unfold SourceTerms.clearedRepresents
  rw [all_iff g]
  simp only [Fm.subst_imp,subst_lt,subst_degreeWord,subst_inst1,subst_agreesAt,
    subst_multiply,subst_natCode,pw,subst_ap2,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero,slot_inst]
  intro j _hj w
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hD (prepend ok (prepend (rows j w) nil)))
  exact close (maximal M x) ctx (agree_chain (item ctx 0)
    (agreement_of_equation (item ctx 0) (item ctx 3))
    (VectorJet.reverse_agreement (item ctx 0)
      (s.row_agreement a b D d j (item ctx 0) (item ctx 1) (item ctx 2))))

#print axioms planned_of_finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
