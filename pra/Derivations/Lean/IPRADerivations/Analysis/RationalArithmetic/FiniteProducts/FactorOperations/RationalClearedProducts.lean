import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalScaledProducts
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # Recover a product from an identity with cleared denominators

Suppose Lᵏ F = Hᵏ B ∏ Rᵢ, with H = L c qᴺ. Divide out Lᵏ and B.
If Dᵢ = (Aᵢ q)ᵏ Rᵢ, the result is (c / ∏ Aᵢ)ᵏ ∏ Dᵢ. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Analysis.RationalScaledProducts

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar (rational_power_product)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_of_product rationalEq_refl rationalEq_trans
  rationalEq_of_eq rationalEq_multiply_congr)
open RationalGaussianEmbedding (embed_equal rational_equal_of_embed)
open RationalJacobiScalar (cancel_left)
open RationalPrimeValuation (nonzero value_power)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L H B F k c q N x : PTm n} {A R D : PTm 2}

theorem power_factor {u : PTm n} (k : PTm n)
    (eq : Γ ⊢[PRAAx] rationalEq H (multiply L u)) :
    Γ ⊢[PRAAx] rationalEq (power H k) (multiply (power L k) (power u k)) := by
  refine rationalEq_trans (rational_equal_of_embed _ _ ?_) (rationalEq_of_eq (rational_power_product L u k))
  exact (power_embedding H k).eqTrans
    ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl k) (embed_equal _ _ eq)).eqTrans
      (power_embedding _ k).eqSymm)

theorem cleared_product (hl : Γ ⊢[PRAAx] nonzero L) (hb : Γ ⊢[PRAAx] nonzero B)
    (ha : Γ ⊢[PRAAx] nonzero (product A N x))
    (hs : Γ ⊢[PRAAx] rationalEq H (multiply L (multiply c (power q N))))
    (hd : Γ ⊢[PRAAx] factors A R D q k N x)
    (ex : Γ ⊢[PRAAx] rationalEq (multiply (power L k) F)
      (multiply (power H k) (multiply B (product R N x)))) :
    Γ ⊢[PRAAx] rationalEq (divide F B)
      (multiply (power (divide c (product A N x)) k) (product D N x)) := by
  have nz := (value_power two L k prime_two hl).andE₁
  apply divide_of_product hb
  apply cancel_left nz
  refine rationalEq_trans ex (rationalEq_trans
    (rationalEq_multiply_congr (power_factor k hs)
      (rationalEq_of_eq (multiply_commutative B (product R N x)))) ?_)
  exact rationalEq_of_eq ((multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr (normalized_product c hd ha) (.eqRefl B)))))

#print axioms power_factor
#print axioms cleared_product

end LeanProofs.IPRA.Analysis.RationalScaledProducts
