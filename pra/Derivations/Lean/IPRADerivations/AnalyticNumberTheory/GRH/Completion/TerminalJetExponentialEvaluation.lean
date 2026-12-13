import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialCharge

/-! Arbitrary finite coefficient tables. The polynomial lists, truncation
degree, extraction index and root residue can all depend on the chosen
monomial. Only the two input lists are required to be p-integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralTerms)
open SpreadCodedPAdicIntegrality (sDivisible)
open TerminalJetDivisibility (degreeExponent homogeneous factorialTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (p D I : PTm 1) (W A B k r : PTm 2)

def evaluation : PTm 2 :=
  series (inst1 p (var 1)) (inst1 D (var 1)) (inst1 I (var 1)) W A B k r (succ k)

theorem evaluation_at (i y : PTm n) :
    inst2 (evaluation p D I W A B k r) i y =
    series (inst1 p y) (inst1 D y) (inst1 I y) (inst2 W i y) (inst2 A i y)
      (inst2 B i y) (inst2 k i y) (inst2 r i y) (succ (inst2 k i y)) := by
  simp only [evaluation,inst2,subst_series,subst_inst1,PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

def tables (m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    coefficients (inst1 p (Syn.shift y)) (inst2 W (var 0) (Syn.shift y))
      (succ (inst2 B (var 0) (Syn.shift y))) ⋏
    coefficients (inst1 p (Syn.shift y)) (inst2 A (var 0) (Syn.shift y))
      (succ (inst2 B (var 0) (Syn.shift y))))

theorem evaluation_integral (C m y : PTm n) (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (inputs : Γ ⊢[PRAAx] tables p W A B m y) :
    Γ ⊢[PRAAx] integralTerms (evaluation p D I W A B k r) (inst1 p y) y m := by
  unfold integralTerms
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_scales,subst_inst1]
  rw [evaluation_at]
  have t := inputs.allOpen.wk.impE hi
  exact series_integral _ _ _ _ _ _ _ _ _ _ hp h t.andE₁ t.andE₂

theorem evaluated_homogeneous (M : PTm 2) (Q : ZB) (N : PTm 1) (C L d m y : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (small : Γ ⊢[PRAAx] lt d (pw (inst1 p y) L))
    (hom : Γ ⊢[PRAAx] homogeneous M Q N d m y)
    (inputs : Γ ⊢[PRAAx] tables p W A B m y) :
    Γ ⊢[PRAAx] sDivisible (inst1 p y) (degreeExponent (inst1 p y) L (inst1 N y) d)
      (rationalJet (factorialTerms M N) (evaluation p D I W A B k r) Q m y) :=
  homogeneous_rational_jet _ _ _ _ _ _ _ _ _ hp small hom
    (evaluation_integral p D I W A B k r C m y hp h inputs)

#print axioms evaluation_at
#print axioms evaluation_integral
#print axioms evaluated_homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
