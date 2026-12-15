import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! Add the four logarithmic allowances with their literal
multiplicities. The two powers can have exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNamedRealOrderTransport (transport)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalCompletionCeilingLogarithm (rational_logarithm_power_order)
open TerminalCompletionHeightLogarithm (rational_logarithm_product)
open TerminalGramProducer (Rates)
open TerminalRateCeiling (under)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product {A B C E D : PTm n} {a b : ZT n} (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] under A B D a) (right : Γ ⊢[PRAAx] under C E D b) :
    Γ ⊢[PRAAx] under (A*C) (B*E) D (a+b) :=
  RationalLogarithmRate.product hD left right

theorem power {A B D : PTm n} {a : ZT n} (k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] under (pw A k) (pw B k) D (ZT.ofNat k*a) :=
  RationalLogarithmRate.power k hD h

theorem change_scale {A B C D : PTm n} {a b : ZT n}
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B C a)
    (eq : Γ ⊢[PRAAx] ZT.eq (a*ZT.ofNat D) (b*ZT.ofNat C)) :
    Γ ⊢[PRAAx] under A B D b :=
  RationalLogarithmRate.change_scale hC hD h eq

def total (u : PTm n) (a b g v : ZT n) := a+ZT.ofNat u*b+ZT.ofNat u*g+v

theorem aggregate {Δ : List (Fm PTm 1)} (z : Rates) (k r D : PTm 1) (a b g v : ZT 1)
    (hD : Δ ⊢[PRAAx] le one D)
    (cov : Δ ⊢[PRAAx] under z.selectedNum z.selectedDen D a)
    (aux : Δ ⊢[PRAAx] under z.shortNum z.shortDen D b)
    (gamma : Δ ⊢[PRAAx] under z.gammaNum z.gammaDen D g)
    (volume : Δ ⊢[PRAAx] under z.volumeNum z.volumeDen D v) :
    Δ ⊢[PRAAx] under (z.numerator k r) (z.denominator k r) D (total (monus k r) a b g v) :=
  product hD (product hD (product hD cov (power _ hD aux)) (power _ hD gamma)) volume

#print axioms aggregate
#print axioms change_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProduct
