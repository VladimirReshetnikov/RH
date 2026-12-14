import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScaleRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFiniteSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUntwist

/-! Recover bounded source scalars from the twisted equality with one common unit coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- One prime-to-p entry of a twisting vector suffices. Only its
coordinate of the lifted equality is needed, before dividing by u. -/
theorem finite_of_twist (s : SourcePlan) (b D d u : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hu : le one u ∈ theory M x)
    (unit : neg (dvd a.p u) ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (rows : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      agreesAt a.p d (multiply (clearedTarget a.p d G j) (natCode u))
        (natCode (s.rowSum a b D d j)) ∈ theory M x) :
    finiteSource a (theory M x) b D d G := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hu (prepend unit (prepend ok nil)))
  let c := untwist a.p d u
  refine ⟨s.scale a.p d c,
    close (maximal M x) ctx (s.scale_fits a b d c (item ctx 0) (item ctx 3)),
    close (maximal M x) ctx (s.scale_small a d c (item ctx 0)),?_⟩
  intro j w
  have t := prepend (rows j w) ctx
  apply close (maximal M x) t
  have h := cancel_twist a.p d u (clearedTarget a.p d G j) _ (item t 1) (item t 2)
    (item t 3) (multiply_guard _ _) (item t 0)
  exact equation_of_agreement (item t 1) (multiply_guard _ _)
    (agree_chain (item t 1) h (natural_agreement (item t 1) (s.scale_row a b D d j c (item t 1)).eqSymm))

#print axioms finite_of_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
