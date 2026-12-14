import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePlanEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingClearSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceGrid

/-! From the finite coefficient comparison recover the entire expansion on every sufficiently wide grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume degreeWord subst_degreeWord)
open TerminalFillingKronecker (labelRange subst_labelRange)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- One coefficient comparison on the actual source words, independent
of both the lift precision and the size of the comparison grid. -/
def plannedSource (Ω : Set (Fm PTm 1)) (b D d : PTm 1) (G : PTm 2) : Prop :=
  ∃ s : SourcePlan, s.fits a b d ∈ Ω ∧
    (s.terms a b d).clearedRepresents a b D d (sourceWidth a b d) G ∈ Ω

theorem expansion_of_plan (H b D d J : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (wide : le (sourceWidth a b d) J ∈ theory M x)
    (h : plannedSource a (theory M x) b D d G) :
    sourceExpansion a (theory M x) H b d J D G := by
  obtain ⟨s,ok,src⟩ := h
  have nil : Uses (theory M x) [] := by simp [Uses]
  have u := prepend ok (prepend src nil)
  have ctx := prepend hp (prepend perm (prepend wide u))
  refine ⟨s.terms a b d,?_,?_,?_⟩
  · exact close (maximal M x) ctx (s.admissible a b d (s.words a b d) (item ctx 3))
  · exact close (maximal M x) ctx (represents_on_grid a _ b D d J G
      ((s.terms a b d).represents_of_cleared a b D d _ G (item ctx 0) (item ctx 4)))
  · exact close (maximal M x) ctx
      (s.evaluates a H b d J (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

#print axioms expansion_of_plan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
