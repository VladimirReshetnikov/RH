import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePlanEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalarTransferSeries

/-! Replace the scalar list by bounded natural residues simultaneously on every source word. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume degreeWord subst_degreeWord)
open TerminalFillingKronecker (labelRange subst_labelRange)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- Interpret each scalar field as a natural number. -/
def natural : SourcePlan := {s with scalar := natCode s.scalar}

def residues (p d : PTm 1) : SourcePlan :=
  {s with scalar := scalarResidue (Syn.shift p) (Syn.shift d) s.scalar}

def small (p d : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶ lt s.scalar (pw (Syn.shift p) (Syn.shift d)))

theorem residues_small {Δ : List (Fm PTm 1)} (d : PTm 1) (hp : Δ ⊢[PRAAx] prime a.p) :
    Δ ⊢[PRAAx] (s.residues a.p d).small a.p d := by
  ipra_enter [_ht] with [hp] using [subst_prime]
  exact scalar_residue_lt _ _ _ hp

theorem residues_fit {Δ : List (Fm PTm 1)} (b d : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (ok : Δ ⊢[PRAAx] s.fits a b d) :
    Δ ⊢[PRAAx] (s.residues a.p d).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

theorem residues_agree {Δ : List (Fm PTm 1)} (b D d j : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hD : Δ ⊢[PRAAx] le one D) (ok : Δ ⊢[PRAAx] s.fits a b d) :
    Δ ⊢[PRAAx] agreesAt a.p zero (inst2 ((s.terms a b d).series a.p D d) j (var 0))
      (inst2 (((s.residues a.p d).natural.terms a b d).series a.p D d) j (var 0)) := by
  refine series_approximation (s.terms a b d) a b D d j (s.residues a.p d).natural.scalar hp hD
    (s.admissible a b d _ ok) ?_
  ipra_enter [ht] with [hp] using [subst_prime]
  exact scalar_residue _ _ _ hp (ok.allOpen.wk.impE ht).andE₂.andE₁

end SourcePlan

#print axioms SourcePlan.residues_small
#print axioms SourcePlan.residues_fit
#print axioms SourcePlan.residues_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
