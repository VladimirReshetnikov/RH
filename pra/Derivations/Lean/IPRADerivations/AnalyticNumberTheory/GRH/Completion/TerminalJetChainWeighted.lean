import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainBorder

/-! The local estimate for a filling with paired variables and arbitrary
row charges. The polynomial comparison uses the original direction
matrix at zero charge. The series comparison uses its row scaling. -/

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
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (imag : Bool) (F d T N p D I R W A M : PTm 1) (Y H B k : PTm 2)

variable (V E J K S Z : PTm 2)

variable (Bsrc Fsrc Q : PTm 2) (b Mat radixTable : PTm 1)

variable (Scaled : PTm 1)

theorem paired_charge (rows U y m : PTm n)
    (layout : Γ ⊢[PRAAx] pairedLayout (inst1 F y) rows (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y)) :
    Γ ⊢[PRAAx] singleCharge (exponents T N) N (coordinates imag F d T)
      (rowCharges U (inst1 N y)) m y
      (fillingCharge (rowCharges U (inst1 N y)) (inst1 F y) (inst1 d y)) :=
  single_charge imag F d T N _ _ _ (paired_columns _ _ _ _ _ layout)
    (paired_bounds _ _ _ _ layout) radix

theorem paired_estimate (C L y rows U m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p y))
    (h : Γ ⊢[PRAAx] scales (inst1 p y) (inst1 D y) (inst1 I y) C)
    (layout : Γ ⊢[PRAAx] pairedLayout (inst1 F y) rows (inst1 d y) (inst1 N y))
    (hb : Γ ⊢[PRAAx] inst1 b y ≐ succ (PTm.pred (inst1 b y)))
    (hm : Γ ⊢[PRAAx] charged (inst1 Mat y) (inst1 Scaled y) (rowCharges U (inst1 N y)) (inst1 b y)
      (ratio (inst1 p y) one zero) (inst1 N y*inst1 b y))
    (radix : Γ ⊢[PRAAx] le (boxes F d y) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (boxes F d y) (pw (inst1 p y) L))
    (hw : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 W y) (inst1 M y))
    (ha : Γ ⊢[PRAAx] coefficients (inst1 p y) (inst1 A y) (inst1 M y))
    (hy : Γ ⊢[PRAAx] directions p Y H (count F d T y) y)
    (hr : Γ ⊢[PRAAx] inst1 R y ≐ total K S m y)
    (hc : Γ ⊢[PRAAx] costs S Z (inst1 I y) m y)
    (hu : Γ ⊢[PRAAx] units V E J (inst1 p y) m y)
    (hx : Γ ⊢[PRAAx] nonzero (target Bsrc Fsrc Q b j y))
    (hs : Γ ⊢[PRAAx] compareSeries (exponents T N) Bsrc N b Scaled radixTable Fsrc
      (evaluated F d p D I R W A M Y H B k) (boxes F d y) (count F d T y) j y)
    (hq : Γ ⊢[PRAAx] supported Bsrc b Q (boxes F d y) j y)
    (hcova : Γ ⊢[PRAAx] comparePolynomial (exponents T N) Bsrc N b Mat radixTable
      (coordinates imag F d T) Q (boxes F d y) (count F d T y) j y
      (scale (inst1 p y) (inst1 D y) (boxes F d y) (inst1 R y) zero (determinantProduct V J K m y))) :
    Γ ⊢[PRAAx] weightedEstimate (inst1 p y) (inst1 D y) (inst1 I y) C
      (boxes F d y) (inst1 N y) L
      (fillingCharge (rowCharges U (inst1 N y)) (inst1 F y) (inst1 d y))
      (total K Z m y) (target Bsrc Fsrc Q b j y) :=
  TerminalJetChain.finite_estimate imag F d T N p D I R W A M Y H B k V E J K S Z
    Bsrc Fsrc Q b Scaled radixTable C L y _ m j
    hp h (paired_bounds _ _ _ _ layout) radix small hw ha hy hr hc hu hx hs hq
    (compare_charged (exponents T N) Bsrc N b Mat Scaled radixTable (coordinates imag F d T) Q
      _ _ _ _ _ _ _ _ _ _ hp hb hm (paired_charge imag F d T N rows U y _ layout radix) hcova)

#print axioms paired_charge
#print axioms paired_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
