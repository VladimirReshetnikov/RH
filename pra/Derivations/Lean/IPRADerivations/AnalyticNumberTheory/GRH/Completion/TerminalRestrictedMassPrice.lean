import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPayment

/-! Pay for two factors of the coefficient sum and one of the
response energy. All three use the chain's refined denominator,
so their three numerator units of rounding are paid explicitly. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMassPrice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalL1 (nonnegative_of_representation)
open RationalArithmetic (order_of_representations)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalRateBudget (raw scale scale_positive)
open TerminalRateCeiling (under top bottom paid fits)
open TerminalRateMargin (cap)
open TerminalRateProduct (change_scale)
open TerminalRestrictedMass (ready)
open TerminalRestrictedPayment (limit)
open private product from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remainder (z a : ZT n) := z-(a+a)-ZT.ofNat (num 3)

theorem split (J : PTm n) (z a : ZT n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] ready (cap J a) (cap J (remainder z a)) (cap J z) := by
  let b := remainder z a
  have p := paid J a hJ
  have q := paid J b hJ
  have charge : Γ ⊢[PRAAx] under (top J a*top J a*top J b) (bottom J a*bottom J a*bottom J b) J z :=
    change_scale hJ hJ (TerminalRateProduct.product hJ (TerminalRateProduct.product hJ p p) q) (by
      apply ZT.derive
      simp only [b,remainder,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
      ipra_simps
      ring)
  have bound := fits _ _ J z hJ charge
  have m := normalize_preserves_value (ZT.ofNat (top J a)) _ p.andE₁.andE₂
  have r := normalize_preserves_value (ZT.ofNat (top J b)) _ q.andE₁.andE₂
  have den := (paid J z hJ).andE₁.andE₂
  refine .andI (nonnegative_of_representation _ _ _ q.andE₁.andE₂ r)
    (order_of_representations _ _ _ _ _ _ (product (product m m) r)
      (normalize_preserves_value (ZT.ofNat (top J z)) _ den) charge.andE₁.andE₂ den ?_)
  ipra_zle sl bound

def mass (D u Y : PTm 1) := cap (scale D u) (ZT.ofNat (scale D u*Y))

def response (D u Y : PTm 1) (C : ZT 1) :=
  cap (scale D u) (remainder (raw u C-ZT.ofNat one) (ZT.ofNat (scale D u*Y)))

theorem priced {Δ : List (Fm PTm 1)} (D u Y : PTm 1) (C : ZT 1)
    (hD : Δ ⊢[PRAAx] le one D) :
    Δ ⊢[PRAAx] ready (mass D u Y) (response D u Y C) (limit D u C) :=
  split _ _ _ (scale_positive D u hD)

#print axioms split
#print axioms priced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedMassPrice
