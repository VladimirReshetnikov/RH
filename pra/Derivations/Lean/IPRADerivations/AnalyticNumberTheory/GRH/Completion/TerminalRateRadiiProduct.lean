import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateRadii

/-! # One product for the four Archimedean prices

The selected radius and the volume correction occur once. The short
radius and the gamma correction occur once per auxiliary column. All
factors are positive fractions and can be smaller than one. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount.Radii

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (Enclosure exponentBound)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalLatticeSample (signedQuote)
open TerminalRateExactFees (Arch)
open TerminalRateVolumeCancellation (combined)

variable {Γ : List (Fm PTm 1)} (b : Radii) (g v : PTm 1)

def exponent :=
  exponentBound b.selectedNum b.selectedDen + exponentBound (zabs (numeratorOf v)) (denominatorOf v) +
    (exponentBound b.shortNum b.shortDen + exponentBound (zabs (numeratorOf g)) (denominatorOf g))

def order (D : PTm 1) := RationalLogarithmRate.precision D (b.exponent g v)

def enclosure (D u : PTm 1) :=
  let e := b.exponent g v
  let R := fun x y => Enclosure.atPrecision x y D e
  let scalar := fun q => R (zabs (numeratorOf q)) (denominatorOf q)
  let main := (R b.selectedNum b.selectedDen).mul (scalar v)
  let aux := (R b.shortNum b.shortDen).mul (scalar g)
  main.mul (aux.pow u)

theorem product_valid {D : PTm 1} (u : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] b.positive) (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero v) :
    Γ ⊢[PRAAx] (b.enclosure g v D u).valid D := by
  refine Enclosure.valid_mul hd (Enclosure.valid_mul hd
    (Enclosure.of_ratio hd h.andE₁ h.andE₂.andE₁ ?_)
    (Enclosure.of_ratio hd hv (RationalArgmin.denominator_positive v) ?_))
    (Enclosure.valid_pow u hd (Enclosure.valid_mul hd
      (Enclosure.of_ratio hd h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ ?_)
      (Enclosure.of_ratio hd hg (RationalArgmin.denominator_positive g) ?_)))
  · exact le_trans (le_add_right _ _) (le_add_right _ _)
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_trans (le_add_right _ _) (le_add_left _ _)
  · exact le_trans (le_add_left _ _) (le_add_left _ _)

def account (a : Arch) (D : PTm 1) :=
  let K := b.order g v D
  signedQuote (b.install K a D) g v D K

theorem combined_price (a : Arch) (D u : PTm 1) :
    combined (initial (b.account g v a D)) u = (b.enclosure g v D u).price := rfl

theorem combined_error (D u : PTm 1) :
    Γ ⊢[PRAAx] (b.enclosure g v D u).error ≐ num 4 * succ u := by
  change Γ ⊢[PRAAx] (two+two)+u*(two+two) ≐ num 4 * succ u
  ipra_ring

#print axioms product_valid
#print axioms combined_price
#print axioms combined_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount.Radii
