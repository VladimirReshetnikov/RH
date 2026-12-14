import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceWidth

/-! Use the exact total degree of a source term to obtain the admissibility bound for its expansion. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A finite list of terms before assigning any coefficients to source words. -/
structure SourcePlan where
  size : PTm 1
  edges : PTm 2
  powers : PTm 2
  length : PTm 2
  prefactor : PTm 2
  degree : PTm 2
  scalar : PTm 2

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def assemble (P : PTm 2) : SourceTerms :=
  ⟨s.size,s.edges,s.powers,s.length,s.prefactor,s.degree,s.scalar,frequencies P⟩

def fits (b d : PTm 1) :=
  let v := ReplayLinear.extend a
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶
    labelRange s.edges s.length v.r ⋏ integral v.p s.scalar ⋏
    (couplingTotal v.p (chosenExponents v.edges s.edges s.length) s.powers s.length + s.degree
      ≐ Syn.shift d) ⋏ degreeWord (Syn.shift d) (volume v.Q (Syn.shift b) v.m) s.prefactor s.degree)

theorem admissible {Δ : List (Fm PTm 1)} (b d : PTm 1) (P : PTm 2)
    (ok : Δ ⊢[PRAAx] s.fits a b d) :
    Δ ⊢[PRAAx] (s.assemble P).admissible a b d := by
  ipra_enter [ht]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (.andI (le_congr (.eqRefl _) h.andE₂.andE₂.andE₁ (le_refl _)) h.andE₂.andE₂.andE₂))

end SourcePlan

#print axioms SourcePlan.admissible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
