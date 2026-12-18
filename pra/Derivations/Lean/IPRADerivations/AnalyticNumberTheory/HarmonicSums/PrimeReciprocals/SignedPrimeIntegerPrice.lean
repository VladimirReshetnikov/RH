import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBinaryPrice
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalIntegerMinorDeterminants
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Binary price of a pair of positive integers

Their product normalizes to a denominator-one code. In particular the
two unit factors fit every binary budget, even zero digits. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open PhiLower (prime_two)
open RationalArithmetic (multiply)
open RationalFactorialIntegral (value_natCode)
open RationalIntegerMinorDeterminants (content_congr normalize_content)
open RationalPrimeValuation (subst_nonzero)

variable {Γ : List (Fm PTm 1)} {s : Scale} {d g H : PTm 1}

theorem binary_nat_product (hn : Γ ⊢[PRAAx] lt one s.N)
    (hd : Γ ⊢[PRAAx] le one d) (hg : Γ ⊢[PRAAx] le one g)
    (cost : Γ ⊢[PRAAx] le (d*g) (pw two H)) :
    Γ ⊢[PRAAx] binaryPrice s (multiply (natCode d) (natCode g)) H := by
  have nz := (value_natCode two _ prime_two (Common.one_le_mul _ _ hd hg)).andE₁
  have e := natCode_multiply (Γ := Γ) d g
  have h := content_congr e.eqSymm (.eqRefl _) (normalize_content (ZT.ofNat (d*g)) (pw two H)
    (le_congr (zabs_ofNat _).eqSymm (.eqRefl _) cost))
  refine .andI ?_ (.andI (lt_congr h.andE₁.eqSymm (.eqRefl _) hn) ?_)
  · ipra_rw [e] using [subst_nonzero]
    exact nz
  · exact le_congr ((congrMul (.eqRefl _) h.andE₁).eqTrans (Common.mul_one_right _)).eqSymm
      (.eqRefl _) h.andE₂

theorem binary_units (H : PTm 1) (hn : Γ ⊢[PRAAx] lt one s.N) :
    Γ ⊢[PRAAx] binaryPrice s (multiply (natCode one) (natCode one)) H :=
  binary_nat_product hn (le_refl _) (le_refl _)
    (le_congr (one_mul one).eqSymm (.eqRefl _) (pw_one_le Common.one_le_two _))

#print axioms binary_nat_product
#print axioms binary_units

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
