import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialFilling

/-! Feed arbitrary finite polynomial directions to both inputs of the
normal form. The valuation estimate then only tests integrality of the
original coefficients and of the directions, before substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (value nonzero)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R W A M : PTm 1) (Y H B k : PTm 2)

def along : PTm 2 := substitute (inst1 W (var 1)) Y (inst1 M (var 1)) H B

theorem along_at (i y : PTm n) :
    inst2 (along W M Y H B) i y =
    substitute (inst1 W y) (inst2 Y i y) (inst1 M y) (inst2 H i y) (inst2 B i y) := by
  simp only [along,inst2,subst_substitute,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

def directions (m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    coefficients (inst1 p (Syn.shift y)) (inst2 Y (var 0) (Syn.shift y))
      (succ (inst2 H (var 0) (Syn.shift y))))

theorem direction_tables (m y : PTm n) (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (hw : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 W y) (inst1 M y))
    (ha : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 A y) (inst1 M y))
    (hy : Γ ⊢[PRAAx] directions p Y H m y) :
    Γ ⊢[PRAAx] tables p (along W M Y H B) (along A M Y H B) B m y := by
  unfold tables
  ipra_enter [hi] with [hp,hw,ha] using [Fermat.subst_prime,subst_coefficients,subst_inst1]
  rw [along_at,along_at]
  have h := hy.allOpen.wk.impE hi
  exact .andI (substitute_integral _ _ _ _ _ _ hp hw h) (substitute_integral _ _ _ _ _ _ hp ha h)

theorem directional_estimate (C L y w t U x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (hw : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 W y) (inst1 M y))
    (ha : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 A y) (inst1 M y))
    (hy : Γ ⊢[PRAAx] directions p Y H (count F d T y) y)
    (hr : Γ ⊢[PRAAx] le (inst1 R y) (inst1 I y*t))
    (hu : Γ ⊢[PRAAx] nonzero U ⋏ ZT.eq (value (inst1 p y) U) (ZT.ofNat zero))
    (hx : Γ ⊢[PRAAx] nonzero x)
    (eq : Γ ⊢[PRAAx] directionIdentity (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y)
      w U x (fillingValue imag F d T N p D I R (along W M Y H B) (along A M Y H B) B k y)) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L w t x :=
  filling_estimate imag F d T N p D I R _ _ B k C L y w t U x hp h labels radix small
    (direction_tables p W A M Y H B _ y hp hw ha hy) hr hu hx eq

#print axioms along_at
#print axioms direction_tables
#print axioms directional_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
