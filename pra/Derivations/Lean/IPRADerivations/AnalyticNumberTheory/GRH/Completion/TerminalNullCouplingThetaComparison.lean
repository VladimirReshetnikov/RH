import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.Algebra.FiniteSeries.RationalDegreeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoordinates

/-! It suffices to identify the finite sums in each coordinate of a single local algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open HeckeColengthResidueSums (scalarVector)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def target {n : ℕ} (p d F R S y : PTm n) :=
  LeanProofs.IPRA.Algebra.FiniteSeries.clearedScalar p d F R S y

/-- Compare the original series coefficient by coefficient. At positive
degree the same X, inverse unit V and tables W and Λ serve every word. -/
def comparison (Ω : Set (Fm PTm 1)) (b D d : PTm 1) (G : PTm 2) : Prop :=
  let q := pw a.p (d+d)
  let word := fun j => degreeWord d (volume a.Q b a.m) j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ F R S X U V W Λ : PTm 1,
    le one F ∈ Ω ∧ lt R (pw q F) ∈ Ω ∧
    (monicPower q F R S X D ≐ scalarVector q F a.p U) ∈ Ω ∧
    (monicMul q F R S U V ≐ unit (monicPacket q F R S)) ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l F ∈ Ω →
      (coefficient a b D d F R S X V W Λ j l ≐
        entry (target a.p d F R S (inst2 G j (var 0))) l) ∈ Ω)

theorem local_rows (g : Generated M x) (b D d F R S X V W Λ : PTm 1) (G : PTm 2)
    (hi : ∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      integral a.p (multiply (natCode (pw a.p (d+d))) (inst2 G j (var 0))) ∈ theory M x)
    (rows : ∀ j l : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      lt l F ∈ theory M x → (coefficient a b D d F R S X V W Λ j l ≐
        entry (target a.p d F R S (inst2 G j (var 0))) l) ∈ theory M x) :
    localExpansion a (theory M x) (plan a b d F R S V W Λ) b D d F R S X G := by
  intro j word
  let s := plan a b d F R S V W Λ
  let Z := s.numerators a.p D d F R S X
  let y := inst2 G j (var 0)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have all : Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (s.rawVector a b d j F Z)) (var 0) ≐
      entry (Syn.shift (target a.p d F R S y)) (var 0)) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro l hl
    change lt l F ∈ theory M x at hl
    change (entry (s.rawVector a b d j F Z) l ≐ entry (target a.p d F R S y) l) ∈ theory M x
    have c := prepend hl (prepend (rows j l word hl) nil)
    exact close (maximal M x) c
      ((coefficient_eq a b D d F R S X V W Λ j l (item c 0)).eqTrans (item c 1))
  have c := prepend (hi j word) (prepend all nil)
  exact close (maximal M x) c (of_coordinates s a b d j F R S y Z (item c 0) (item c 1))

#print axioms local_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
