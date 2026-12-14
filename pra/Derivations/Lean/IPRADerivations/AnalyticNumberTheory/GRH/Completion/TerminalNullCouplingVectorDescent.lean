import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorWords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSource

/-! One solution by residue words suffices for the scalar congruences at every source word. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Descend all rows using a single projection of the term coefficients.
The width F is arbitrary and need not be the later comparison degree. -/
theorem finite_of_words (s : SourcePlan) (b D d F : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hF : lt zero F ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (rows : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      (s.unpack a.p d F).vectorEquation a b D d j F (clearedTarget a.p d G j) ∈ theory M x) :
    finiteSource a (theory M x) b D d G := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hF (prepend ok nil))
  refine ⟨(s.unpack a.p d F).projected,
    close (maximal M x) ctx (s.projected_fits a b d F (item ctx 0) (item ctx 2)),
    close (maximal M x) ctx (s.projected_small a d F (item ctx 0) (item ctx 1)),?_⟩
  intro j w
  have u := prepend (rows j w) ctx
  exact close (maximal M x) u ((s.unpack a.p d F).projected_equation a b D d j F _
    (item u 1) (item u 2) (item u 0))

#print axioms finite_of_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
