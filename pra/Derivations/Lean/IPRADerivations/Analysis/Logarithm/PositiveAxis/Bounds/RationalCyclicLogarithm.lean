import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound

/-! # Logarithmic cost of cyclic differences after a scalar normalization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalCyclicAction (bound)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm n} {a : ZT n}

theorem under_cyclic_cap (f : PTm n)
    (h : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) one a) :
    let q := multiply (multiply c c) (bound (natCode one) f)
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) one
      (ZT.ofNat two*a+ZT.ofNat (two*f)) := by
  have u := under_normalize (under_one (Γ := Γ) one (le_refl one))
  have v := under_normalize (under_four_power (Γ := Γ) f)
  have h₁ := under_multiply (le_refl one) h h
  have h₂ := under_multiply (le_refl one) u v
  exact under_weaken (le_refl one) (under_multiply (le_refl one) h₁ h₂) (by unfold two; ipra_zle 0)

#print axioms under_cyclic_cap

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
