import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalAdjustment

/-! # Shifting a lower valuation bound by a rational factor

A bound conditional on a nonzero product does not require a separate
nonvanishing hypothesis on either input. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valuationBound (p u i r y : PTm n) :=
  nonzero y ⟶ zle (ν p r + ZT.ofNat i) (ZT.ofNat u + ν p y)
ipra_subst valuationBound [subst_nonzero,subst_value]

theorem valuation_bound_mul (p u i c r y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] valuationBound p u i r y) :
    Γ ⊢[PRAAx] nonzero (multiply c y) ⟶ zle (ν p r + (ZT.ofNat i + ν p c))
      (ZT.ofNat u + ν p (multiply c y)) := by
  refine .impI ?_
  have factors := RationalPrimeFactors.factors c y (Prf.hyp0 (Γ := Γ) (φ := nonzero (multiply c y)))
  have prod := (value_multiply p c y hp.wk factors.andE₁ factors.andE₂).andE₂
  refine zle_congr ?_ ?_ (zle_add (h.wk.impE factors.andE₂) (zle_refl (ν p c)))
  · simp only [ZT.toZ_add, _root_.add_assoc]
  · rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq prod,ZT.toZ_add]
    ring

#print axioms valuation_bound_mul

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
