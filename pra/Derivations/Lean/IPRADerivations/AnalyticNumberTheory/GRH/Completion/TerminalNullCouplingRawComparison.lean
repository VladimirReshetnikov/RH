import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrimitive

/-! Descend the uncorrected expansion at a single coordinate of a primitive twisting element. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Coordinate comparison with the original exponential sum. The
two powers of p^d clear the source coefficient and the denominator
respectively. This condition does not refer to the rounded weights. -/
def rawComparison (Ω : Set (Fm PTm 1)) (s : SourcePlan) (b d F T : PTm 1) (Z G : PTm 2) : Prop :=
  ∀ j l : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ Ω → lt l F ∈ Ω →
    agreesAt a.p (d+d) (multiply (natCode (pw a.p d))
      (multiply (clearedTarget a.p d G j) (natCode (entry T l))))
      (natCode (entry (s.rawVector a b d j F Z) l)) ∈ Ω

theorem finite_of_raw (g : Generated M x) (s : SourcePlan) (b D d F T : PTm 1) (Z G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (prim : primitiveVector a.p F T ∈ theory M x)
    (ok : s.natural.fits a b d ∈ theory M x)
    (v : s.vectorSplits a.p D d F Z ∈ theory M x)
    (rows : rawComparison a (theory M x) s b d F T Z G) :
    finiteSource a (theory M x) b D d G := by
  obtain ⟨l,hl,hu,unit⟩ := primitive_coordinate g a.p F T hp prim
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hD (prepend hl (prepend ok (prepend v nil))))
  refine finite_of_twist a (s.atCoordinate l) b D d (entry T l) G hp hu unit
    (close (maximal M x) ctx (s.at_fits a b d l (item ctx 0) (item ctx 3))) ?_
  intro j w
  have t := prepend (rows j l w hl) ctx
  exact close (maximal M x) t (s.raw_descent a b D d j F l _ Z (item t 1) (item t 2)
    (item t 3) (item t 4) (item t 5) (item t 0))

#print axioms finite_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
