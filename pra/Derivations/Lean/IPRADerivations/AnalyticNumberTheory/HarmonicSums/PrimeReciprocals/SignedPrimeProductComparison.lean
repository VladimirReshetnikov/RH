import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProductHeight
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair

/-! # Global comparisons for signed prime products

Cross-multiply the positive and negative prime powers once, without
first reducing either product. A single upper bound on this quotient
suffices, even if the majorant fails to dominate individual prime powers.
A version using the finite logarithm enclosure only needs an inequality
between natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFinitePart (exponentProduct product_positive)
open RationalLogarithmRate (under under_normalize under_mono under_weaken
  top bottom under_of_ceiling)

variable {Γ : List (Fm PTm 1)} {A B N T c : PTm 1} {a H : ZT 1} {D : ZT 2}

def majorant (D : ZT 2) (N A B : PTm 1) :=
  le (exponentProduct D.pos N (var 0)*B) (exponentProduct D.neg N (var 0)*A)

theorem quote_of_majorant (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] majorant D N A B) (rate : Γ ⊢[PRAAx] under A B T a)
    (cap : Γ ⊢[PRAAx] zle a (ZT.ofNat c*H-ZT.ofNat T)) :
    Γ ⊢[PRAAx] productQuote D N T c H :=
  under_normalize (under_mono (.andI (product_positive D.pos N (var 0))
    (product_positive D.neg N (var 0))) (under_weaken ht rate cap) h)

def productTest (D : ZT 2) (N T c : PTm 1) (H : ZT 1) :=
  let z := ZT.ofNat c*H-ZT.ofNat T-ZT.ofNat one
  majorant D N (top T z) (bottom T z)

theorem quote_of_test (ht : Γ ⊢[PRAAx] le one T) (h : Γ ⊢[PRAAx] productTest D N T c H) :
    Γ ⊢[PRAAx] productQuote D N T c H :=
  under_normalize (under_of_ceiling _ _ _ _ ht (.andI (product_positive D.pos N (var 0))
    (product_positive D.neg N (var 0))) (le_congr (.eqRefl _) (mul_comm _ _) h))

#print axioms quote_of_majorant
#print axioms quote_of_test

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
