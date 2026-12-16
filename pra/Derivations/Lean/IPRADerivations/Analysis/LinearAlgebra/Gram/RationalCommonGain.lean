import IPRADerivations.Analysis.LinearAlgebra.Gram.PairedDiscriminants

/-! # Gain when the complementary dimension vanishes

The empty Gram determinants are one. The two complementary
bounds reduce to bounds on the same discriminant, so the gain
uses only the index restrictions and the two local inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ z r s c r' s' c' : PTm n}

def commonBound (D G T z I τ : PTm n) := le (D*pw (τ*z*T) two) (pw I two*G)

ipra_subst commonBound

theorem empty_split (h : Γ ⊢[PRAAx] commonBound D G T z I τ) :
    Γ ⊢[PRAAx] splitBound D G T z I τ one one :=
  .andI (le_refl _) (le_congr (by ipra_ring) (by ipra_ring) h)

theorem common_gain
    (first : Γ ⊢[PRAAx] localIndex r s c I σ)
    (second : Γ ⊢[PRAAx] localIndex r' s' c' J τ)
    (left : Γ ⊢[PRAAx] commonBound D G T z I τ)
    (right : Γ ⊢[PRAAx] commonBound D F T z J σ) :
    Γ ⊢[PRAAx] gain D G F T z one := by
  have h := split_product (index_le first) (index_le second) second.andE₂.andE₁
    first.andE₂.andE₁ (empty_split left) (empty_split right)
  exact le_congr (by ipra_ring) (by ipra_pow_eq) h

#print axioms common_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants
