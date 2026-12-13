import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainHomogeneous
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialFinite

/-! The finite local estimate at the source pairing. Instead of a
comparison of full jets, use the two degree-restricted substitution
comparisons for the explicit table kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential
open TerminalJetDivisibility (exponents coordinates coordinates_homogeneous)
open RationalPrimeValuation (nonzero)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R W A M : PTm 1) (Y H B k : PTm 2)

variable (V E J K S Z : PTm 2)

variable (Bsrc Fsrc Q : PTm 2) (b Mat radixTable : PTm 1)

def evaluated : PTm 2 :=
  evaluation p D I (along W M Y H B) (along A M Y H B) B k (rootIndex F d D R)

def target (j y : PTm n) := pairing Q (source Bsrc b Fsrc) j y

theorem finite_estimate (C L y w m j : PTm n)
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
    (hx : Γ ⊢[PRAAx] nonzero (target Bsrc Fsrc Q b j y))
    (hs : Γ ⊢[PRAAx] compareSeries (exponents T N) Bsrc N b Mat radixTable Fsrc
      (evaluated F d p D I R W A M Y H B k) (boxes F d y) (count F d T y) j y)
    (hq : Γ ⊢[PRAAx] supported Bsrc b Q (boxes F d y) j y)
    (hcova : Γ ⊢[PRAAx] comparePolynomial (exponents T N) Bsrc N b Mat radixTable
      (coordinates imag F d T) Q (boxes F d y) (count F d T y) j y
      (scale (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y) w (determinantProduct V J K m y))) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L w (total K Z m y) (target Bsrc Fsrc Q b j y) :=
  TerminalJetExponential.finite_estimate imag F d T N p D I R W A M Y H B k V E J K S Z
    C L y w m _ hp h labels radix small hw ha hy hr hc hu hx
    (homogeneous_direction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (coordinates_homogeneous imag F d T N _ y labels radix) hs hq hcova)

#print axioms finite_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
