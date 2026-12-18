import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectedHeight
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Four factors of an inverse Gram ratio

Use the projected determinant to replace the denominator of the
ratio. Insert two copies of the reciprocal of a nonzero reference
scalar and compensate them in the residual test ratio. A positive
integer prefactor can only decrease the finite charge. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide reciprocal subst_divide subst_reciprocal)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuation (nonzero value value_power value_multiply)
open RationalPrimeValuationOrder (value_divide value_reciprocal)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (A : Projection n) (a x : PTm n) := multiply (natCode a) (divide x A.gram)

def residual (A : Projection n) (u : PTm n) := divide (power u two) A.cross

theorem ratio_at (A : Projection 2) (a x : PTm 2) (i y : PTm n) :
    inst2 (A.ratio a x) i y = (A.atEntry i y).ratio (inst2 a i y) (inst2 x i y) := by
  simp only [ratio,inst2,subst_multiply,subst_natCode,subst_divide]
  rw [← gram_at]
  rfl

theorem residual_at (A : Projection 2) (u : PTm 2) (i y : PTm n) :
    inst2 (A.residual u) i y = (A.atEntry i y).residual (inst2 u i y) := by
  simp only [residual,inst2,subst_divide,subst_power,two,one,PTm.subst_succ,PTm.subst_zero]
  rw [← cross_at]
  rfl

variable {A : Projection n} {p D a x u : PTm n}

theorem four_factors (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] A.checks p D)
    (ha : Γ ⊢[PRAAx] le one a) (hx : Γ ⊢[PRAAx] nonzero x)
    (hu : Γ ⊢[PRAAx] nonzero u) :
    Γ ⊢[PRAAx] nonzero (A.ratio a x) ⋏ nonzero (A.residual u) ⋏
      zle (-value p (A.ratio a x))
        (-value p x + -value p A.scalar + ZT.ofNat two*(-value p (reciprocal u)) +
          -value p (A.residual u)) := by
  have det := (valuation hp h).andE₂
  have int := value_natCode _ _ hp ha
  have quot := value_divide _ _ _ hp hx h.andE₁.andE₁
  have scaled := value_multiply _ _ _ hp int.andE₁ quot.andE₁
  have sq := value_power _ _ two hp hu
  have aux := value_reciprocal _ _ hp hu
  have pair := value_divide _ _ _ hp sq.andE₁ h.andE₁.andE₂.andE₁
  refine .andI scaled.andE₁ (.andI pair.andE₁ ?_)
  unfold ratio residual
  ipra_zle 𝔞 (val p a) with ZT.toZ_eq scaled.andE₂ + ZT.toZ_eq int.andE₂ +
    ZT.toZ_eq quot.andE₂ - ZT.toZ_eq det - 2*ZT.toZ_eq aux.andE₂ -
    ZT.toZ_eq pair.andE₂ - ZT.toZ_eq sq.andE₂

#print axioms four_factors

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
