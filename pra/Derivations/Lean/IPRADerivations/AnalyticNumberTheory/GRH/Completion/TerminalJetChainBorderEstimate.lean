import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainMatrix

/-! A local estimate for the parent of a bordering instance. Both the
direction matrix and the total charge are computed from the row prices.
Only the original zero-charge polynomial comparison is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential
open TerminalJetDivisibility (exponents coordinates coordinates_homogeneous)
open RationalPrimeValuation (nonzero ratio)
open SourceCoefficientReductionPivotLayout (borderLayout)
open TerminalBorderingColumns (columnCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R W A M : PTm 1) (Y H B k : PTm 2)

variable (V E J K S Z : PTm 2)

variable (Bsrc Fsrc Q : PTm 2) (b Mat radixTable : PTm 1)

variable (U : PTm 1)

theorem border_estimate (C L y G rows profile cut u m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (layout : Γ ⊢[PRAAx] borderLayout (inst1 F y) G rows profile cut u (inst1 N y))
    (hd : Γ ⊢[PRAAx] le (inst1 d y) (columnCount profile))
    (hb : Γ ⊢[PRAAx] inst1 b y ≐ succ (PTm.pred (inst1 b y)))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (hw : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 W y) (inst1 M y))
    (ha : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 A y) (inst1 M y))
    (hy : Γ ⊢[PRAAx] directions p Y H (count F d T y) y)
    (hr : Γ ⊢[PRAAx] inst1 R y ≐ total K S m y)
    (hc : Γ ⊢[PRAAx] costs S Z (inst1 I y) m y)
    (hu : Γ ⊢[PRAAx] units V E J (inst1 p y) m y)
    (hx : Γ ⊢[PRAAx] nonzero (target Bsrc Fsrc Q b j y))
    (hs : Γ ⊢[PRAAx] compareSeries (exponents T N) Bsrc N b (newMatrix Mat p U N b) radixTable Fsrc
      (evaluated F d p D I R W A M Y H B k) (boxes F d y) (count F d T y) j y)
    (hq : Γ ⊢[PRAAx] supported Bsrc b Q (boxes F d y) j y)
    (hcova : Γ ⊢[PRAAx] comparePolynomial (exponents T N) Bsrc N b Mat radixTable
      (coordinates imag F d T) Q (boxes F d y) (count F d T y) j y
      (scale (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y) zero (determinantProduct V J K m y))) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L
      (fillingCharge (rowCharges (inst1 U y) (inst1 N y)) (inst1 F y) (inst1 d y))
      (total K Z m y) (target Bsrc Fsrc Q b j y) :=
  paired_estimate imag F d T N p D I R W A M Y H B k V E J K S Z
    Bsrc Fsrc Q b Mat radixTable (newMatrix Mat p U N b) C L y rows (inst1 U y) m j
    hp h (parent_layout _ _ _ _ _ _ _ _ layout hd) hb (new_matrix_charged _ _ _ _ _ _)
    radix small hw ha hy hr hc hu hx hs hq hcova

#print axioms border_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
