import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ShiftPrice
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor

/-! Convert the cleared selector estimate to a signed lower bound on the
prime valuation of the same entry, or of a rational multiple of it. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ExponentialScales (scales)
open RationalPrimeValuation (value nonzero value_multiply)
open RationalArithmetic (multiply)
open PolynomialBisection (zle_scale_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The target ℓ fits the cleared estimate before any rounding. -/
def selectorTariff (p J D I C d cost w fees : PTm n) (ℓ : ZT n) :=
  zle (ZT.ofNat (pw p J*D)*(ℓ + ZT.ofNat (w+cost)) + ZT.ofNat (I*fees))
    (ZT.ofNat (pw p J*monus C one*d))
ipra_subst selectorTariff

theorem selector_floor (p J D I C d cost w fees x : PTm n) (ℓ : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (tariff : Γ ⊢[PRAAx] selectorTariff p J D I C d cost w fees ℓ)
    (est : Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees x) :
    Γ ⊢[PRAAx] zle ℓ (value p x) := by
  have hJ := pw_one_le (le_trans Common.one_le_two hp.andE₁) J
  apply zle_scale_cancel (Common.one_le_mul _ _ hJ hs.andE₁)
  unfold selectorTariff at tariff
  unfold clearedEstimate at est
  ipra_zle zsl tariff + zsl est

/-- The strict comparison at ℓ − 1 also suffices, by discreteness. -/
theorem selector_strict_floor (p J D I C d cost w fees x : PTm n) (ℓ : ZT n)
    (tariff : Γ ⊢[PRAAx] neg (zle (ZT.ofNat (pw p J*monus C one*d))
      (ZT.ofNat (pw p J*D)*(ℓ - ZT.ofNat one + ZT.ofNat (w+cost)) + ZT.ofNat (I*fees))))
    (est : Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees x) :
    Γ ⊢[PRAAx] zle ℓ (value p x) := by
  let v := value p x
  ipra_cases (lt_or_le (v.pos + ℓ.neg) (ℓ.pos + v.neg)) as [low,ok] with [tariff,est]
  · have bad : lt (v.pos + ℓ.neg) (ℓ.pos + v.neg) :: Γ ⊢[PRAAx] zle (v + ZT.ofNat one) ℓ := by
      change _ ⊢[PRAAx] le (v.pos + one + ℓ.neg) (ℓ.pos + (v.neg + zero))
      ipra_le sl low
    refine .botE _ (tariff.impE ?_)
    unfold clearedEstimate at est
    unfold v at bad
    ipra_zle zsl est + 𝔞 (pw p J*D) * zsl bad
  · exact ok

/-- Charge the multiplier's valuation only once, in the target for x. -/
theorem selector_product_floor (p J D I C d cost w fees c x : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hc : Γ ⊢[PRAAx] nonzero c) (hx : Γ ⊢[PRAAx] nonzero x)
    (tariff : Γ ⊢[PRAAx] selectorTariff p J D I C d cost w fees (k - value p c))
    (est : Γ ⊢[PRAAx] clearedEstimate p J D I C d cost w fees x) :
    Γ ⊢[PRAAx] nonzero (multiply c x) ⋏ zle k (value p (multiply c x)) := by
  have lower := selector_floor _ _ _ _ _ _ _ _ _ _ _ hp hs tariff est
  have mul := value_multiply _ _ _ hp hc hx
  refine .andI mul.andE₁ ?_
  ipra_zle zsl lower with ZT.toZ_eq mul.andE₂

/-- A zero product requires no comparison. The estimate and tariff may
both be established after excluding zero factors. -/
theorem priced_product_floor (p J D I C d cost w fees c y : PTm n) (k : ZT n) :
    Γ ⊢[PRAAx] prime p ⟶ scales p D I C ⟶
      (nonzero y ⟶ clearedEstimate p J D I C d cost w fees y) ⟶
      (nonzero c ⟶ nonzero y ⟶ selectorTariff p J D I C d cost w fees (k - value p c)) ⟶
      RationalPrimeSumFloor.atLeast p k (multiply c y) := by
  unfold RationalPrimeSumFloor.atLeast
  ipra_enter [hp,hs,est,tariff,nz]
  have factors := RationalPrimeFactors.factors _ _ nz
  exact (selector_product_floor _ _ _ _ _ _ _ _ _ _ _ _ hp hs factors.andE₁ factors.andE₂
    ((tariff.impE factors.andE₁).impE factors.andE₂) (est.impE factors.andE₂)).andE₂

#print axioms priced_product_floor
#print axioms subst_selectorTariff
#print axioms selector_floor
#print axioms selector_strict_floor
#print axioms selector_product_floor

end LeanProofs.IPRA.Analysis.GradedExponential
