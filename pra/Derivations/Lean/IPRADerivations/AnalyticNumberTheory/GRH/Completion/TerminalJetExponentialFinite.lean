import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialCosts

/-! The finite directional estimate for filling polynomials with matrix
multiplicities used both in the root cost and the unit factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R W A M : PTm 1) (Y H B k : PTm 2)

variable (V E J K S Z : PTm 2)

theorem finite_estimate (C L y w m x : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (hw : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 W y) (inst1 M y))
    (ha : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 A y) (inst1 M y))
    (hy : Γ ⊢[PRAAx] directions p Y H (count F d T y) y)
    (hr : Γ ⊢[PRAAx] inst1 R y ≐ total K S m y)
    (hc : Γ ⊢[PRAAx] costs S Z (inst1 I y) m y)
    (hu : Γ ⊢[PRAAx] units V E J (inst1 p y) m y)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (eq : Γ ⊢[PRAAx] directionIdentity (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y)
      w (determinantProduct V J K m y) x (fillingValue imag F d T N p D I R (along W M Y H B) (along A M Y H B) B k y)) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L w (total K Z m y) x :=
  directional_estimate imag F d T N p D I R W A M Y H B k C L y w _ _ x
    hp h labels radix small hw ha hy
    (le_congr hr.eqSymm (.eqRefl _) (total_bound K S Z _ _ _ hc))
    (determinant_unit V E J K _ _ _ hp hu) hx eq

#print axioms finite_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
