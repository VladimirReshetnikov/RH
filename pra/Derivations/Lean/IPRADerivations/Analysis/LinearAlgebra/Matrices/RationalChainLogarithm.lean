import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainMultiplier
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower

/-! # Archimedean bound for the full chain multiplier -/

set_option autoImplicit false
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (under scalarFactors under_multiply under_scalar_power under_scalar_product)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm 2} {A : ZB} {h₀ N u z D : PTm n} {b : ZT n}

theorem under_multiplier (k : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (base : Γ ⊢[PRAAx] under (zabs (numeratorOf h₀)) (denominatorOf h₀) D b)
    (costs : Γ ⊢[PRAAx] scalarFactors h A N u D z) :
    let q := multiplier h h₀ k N u
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*b + A.sum N z) :=
  under_multiply hd (under_scalar_power k hd base) (under_scalar_product hd costs)

#print axioms under_multiplier

end LeanProofs.IPRA.Analysis.RationalChainVolume
