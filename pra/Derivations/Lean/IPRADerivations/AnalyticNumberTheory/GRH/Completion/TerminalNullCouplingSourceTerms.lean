import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPairFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceContraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceSubst

/-! Describe the three finite checks on the source expansion, separating its scalar and degree bounds from the two coefficient identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (degreeWord volume subst_volume)
open TerminalFillingKronecker (labelRange)
open TerminalJetExponential (scales)
open ReplayLinear (needed)
open LiftDual (sumSource pairing)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Index a finite expansion by a term number and the free parameter.
The natural coefficients use an additional first argument for the source label. -/
structure SourceTerms where
  size : PTm 1
  edges : PTm 2
  powers : PTm 2
  length : PTm 2
  prefactor : PTm 2
  degree : PTm 2
  scalar : PTm 2
  coefficients : PTm 3

namespace SourceTerms

variable (s : SourceTerms) (a : FamilyNetwork 1)

def weights (p D d : PTm 1) :=
  unitScale (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length s.scalar

def series (p D d : PTm 1) :=
  sumSource (sourceMatrix s.coefficients (s.weights p D d)) s.size

def admissible (b d : PTm 1) :=
  let v := ReplayLinear.extend a
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶
    labelRange s.edges s.length v.r ⋏ integral v.p s.scalar ⋏
    le (couplingTotal v.p (chosenExponents v.edges s.edges s.length) s.powers s.length + s.degree)
      (Syn.shift d) ⋏ degreeWord (Syn.shift d) (volume v.Q (Syn.shift b) v.m) s.prefactor s.degree)

def matchesColumn (H b d J j l : PTm 1) (B : PTm 3) :=
  let v := ReplayLinear.extend a
  let q := pw v.p (Syn.shift d)
  let U := volume a.Q b a.m
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶
    rem (contraction d U j s.coefficients B (Syn.shift J) (var 0) (Syn.shift (var 0)) (Syn.shift l)) q ≐
      rem (sourceCoordinate v (Syn.shift H) (Syn.shift b) (Syn.shift d)
        s.edges s.powers s.length s.prefactor (Syn.shift l) (Syn.shift j)) q)

def represents (b D d J : PTm 1) (G : PTm 2) :=
  let U := volume a.Q b a.m
  let x := Syn.shift (var 0 : PTm 1)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    degreeWord (inst1 d x) (inst1 U x) (var 0) (inst1 d x) ⟶
    agreesAt (Syn.shift a.p) zero (inst2 G (var 0) x) (inst2 (s.series a.p D d) (var 0) x))

end SourceTerms

theorem source_index (f : PTm 2) : inst2 f (var 0) (Syn.shift (var 0)) = f := by
  have h : (![var 0, Syn.shift (var 0)] : Fin 2 → PTm 2) = Syn.var := by
    funext i
    fin_cases i <;> rfl
  rw [inst2,h,Syn.subst_id]

#print axioms source_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
