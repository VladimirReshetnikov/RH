import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingCoefficients

/-! Apply the finite exponential jet estimate to either signed coordinate
of a filling polynomial. The sole comparison of the evaluated jet with
the target x is the directional identity, at the residue of B+R. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (value nonzero)
open SpreadCodedPAdicIntegrality (sDivisible)
open TerminalJetDivisibility (degreeExponent factorialTerms coordinates exponents coordinates_homogeneous)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R : PTm 1) (W A B k : PTm 2)

def count (y : PTm n) :=
  succ (fillingHorizon (inst1 F y) (succ (inst1 T y)) (inst1 d y))

def boxes (y : PTm n) := traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)

def rootIndex : PTm 2 := rem (boxes F d (var 1)+inst1 R (var 1)) (inst1 D (var 1))

theorem rootIndex_at (i y : PTm n) :
    inst2 (rootIndex F d D R) i y = rem (boxes F d y+inst1 R y) (inst1 D y) := by
  simp only [rootIndex,boxes,inst2,rem,subst_ap2,PTm.subst_add,subst_traceHeightSum,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

def fillingValue (y : PTm n) :=
  rationalJet (factorialTerms (exponents T N) N)
    (evaluation p D I W A B k (rootIndex F d D R))
    (coordinates imag F d T) (count F d T y) y

theorem filling_divisible (C L y : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (inputs : Γ ⊢[PRAAx] tables p W A B (count F d T y) y) :
    Γ ⊢[PRAAx] sDivisible (inst1 p y)
      (degreeExponent (inst1 p y) L (inst1 N y) (boxes F d y))
      (fillingValue imag F d T N p D I R W A B k y) :=
  evaluated_homogeneous p D I W A B k (rootIndex F d D R) _ _ _ C L _ _ _ hp h small
    (coordinates_homogeneous imag F d T N _ y labels radix) inputs

theorem filling_estimate (C L y w t U x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (inputs : Γ ⊢[PRAAx] tables p W A B (count F d T y) y)
    (hr : Γ ⊢[PRAAx] le (inst1 R y) (inst1 I y*t))
    (hu : Γ ⊢[PRAAx] nonzero U ⋏ ZT.eq (value (inst1 p y) U) (ZT.ofNat zero))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (eq : Γ ⊢[PRAAx] directionIdentity (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y)
      w U x (fillingValue imag F d T N p D I R W A B k y)) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L w t x :=
  charged_bound _ _ _ _ _ _ _ _ _ _ _ _ _ hp h hr hu hx
    (filling_divisible imag F d T N p D I R W A B k C L y hp h labels radix small inputs) eq

#print axioms rootIndex_at
#print axioms filling_divisible
#print axioms filling_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
