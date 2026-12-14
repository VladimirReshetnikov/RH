import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalConstant

/-! One untwisted local calculation gives the full scalar source criterion at every degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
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


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelNumerals (Generated)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- An untwisted coefficient calculation in a finite monic algebra.
At degree zero the modulus is one and the algebra guards are unnecessary. -/
def localSource (Ω : Set (Fm PTm 1)) (b D d : PTm 1) (G : PTm 2) : Prop :=
  let q := pw a.p (d+d)
  ∃ (s : SourcePlan) (F R S X : PTm 1),
    s.natural.fits a b d ∈ Ω ∧ localExpansion a Ω s b D d F R S X G ∧
    (le one d ∈ Ω → le one F ∈ Ω ∧ lt R (pw q F) ∈ Ω ∧
      ∃ U V : PTm 1, (monicPower q F R S X D ≐ scalarVector q F a.p U) ∈ Ω ∧
        (monicMul q F R S U V ≐ unit (monicPacket q F R S)) ∈ Ω)

theorem finite_of_local (g : Generated M x) (b D d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (h : localSource a (theory M x) b D d G) :
    finiteSource a (theory M x) b D d G := by
  obtain ⟨s,F,R,S,X,ok,rows,algebra⟩ := h
  by_cases hz : (d ≐ zero) ∈ theory M x
  · exact finite_of_local_zero a s b D d F R S X G hp hz ok rows
  have nz : neg (d ≐ zero) ∈ theory M x := hz
  have ctx := prepend nz (by simp [Uses] : Uses (theory M x) [])
  have hd := close (maximal M x) ctx (OrderTactics.one_le_of_ne_zero (item ctx 0))
  obtain ⟨hF,hR,U,V,root,inv⟩ := algebra hd
  exact finite_of_local_pos a g s b D d F R S X U V G hp hD hd hF hR root inv ok rows

#print axioms finite_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
