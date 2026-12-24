import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalSpectralBound
import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary

/-! # A cubic exponent for an integral determinant

A matrix of order at most w with entries of magnitude at most
2^(k w²) has determinant of magnitude at most 2^((k+1) w³).
The estimate applies to singular matrices as well. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSpectralBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BrunElementary (succ_le_two_pow)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k w : PTm n}

theorem binary_weight (dim : Γ ⊢[PRAAx] le m w)
    (integral : Γ ⊢[PRAAx] integerRect A m m)
    (cap : Γ ⊢[PRAAx] entries A m m (pw two (k*pw w two))) :
    Γ ⊢[PRAAx] le (weight A m) (pw two (succ k * pw w (num 3))) := by
  have wm := le_trans dim (le_trans (le_succ_self _) (succ_le_two_pow _))
  have up := le_trans wm (pw_le_pw_exp Common.one_le_two (le_base_pw Common.one_le_two))
  have base := le_congr (.eqRefl _) (pw_add two (pw w two) (k*pw w two)).eqSymm
    (mul_le_mul_right _ up)
  have cost : Γ ⊢[PRAAx] le ((pw w two+k*pw w two)*m) (succ k * pw w (num 3)) := by
    refine le_congr (.eqRefl _) ?_ (mul_le_mul_left _ dim)
    ipra_rw [pw_succ w two]
    ipra_ring
  exact le_trans (weight_bound integral cap) (le_trans
    (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw m base))
    (pw_le_pw_exp Common.one_le_two cost))

#print axioms binary_weight

end LeanProofs.IPRA.Analysis.RationalSpectralBound
