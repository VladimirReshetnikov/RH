import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRounding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.OrderTactics

/-! # The reciprocal of an upper dyadic approximation

A lower bound on a signed fraction in absolute value bounds the
embedded reciprocal. For the dyadic approximation of A/B the bound
is B/A, even when the rounding is exact. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv_pos)
open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat zabs_scale)
open GaussianRationalMetric (bounded)
open RationalArithmetic (represents)
open RationalDivision (reciprocal reciprocal_represents)
open RationalEnergyComparison (absolute_cross)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalPrimeValuation (nonzero nonzero_iff_of_representation)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm n}

namespace RationalGaussianEmbedding

theorem bounded_reciprocal_of_cross {q D : PTm n} {a : ZT n}
    (hA : Γ ⊢[PRAAx] le one A) (hd : Γ ⊢[PRAAx] le one D)
    (rep : Γ ⊢[PRAAx] represents q a D)
    (h : Γ ⊢[PRAAx] le (A*D) (B*zabs a)) :
    Γ ⊢[PRAAx] bounded (embed (reciprocal q)) B A := by
  have pos := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_mul _ _ hA hd) h)
  have nz := (nonzero_iff_of_representation hd rep).iffMpr pos
  refine (bounded_fraction_iff B (Common.one_le_mul _ _ nz nz) hA
    (reciprocal_represents q nz)).iffMpr ?_
  ipra_rw [zabs_scale _ _]
  apply Common.mul_cancel_le hd
  ipra_le 𝔞 (denominatorOf q*zabs (numeratorOf q))*sl h with
    𝔞 (B*zabs (numeratorOf q))*natEq (absolute_cross rep)

#print axioms bounded_reciprocal_of_cross

end RationalGaussianEmbedding

namespace RationalDyadicRounding

open RationalGaussianEmbedding (embed bounded_reciprocal_of_cross)

theorem scalar_nonzero (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] nonzero (scalar A B) :=
  RationalNonzero.nonzero_fraction_of_pos
    (ceilDiv_pos (Common.one_le_mul _ _ ha (den_positive B)) hb) (den_positive B)

theorem reciprocal_bound (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded (embed (reciprocal (scalar A B))) B A := by
  refine bounded_reciprocal_of_cross ha (den_positive B)
    (normalize_preserves_value (ZT.ofNat (numAt A B)) _ (den_positive B)) ?_
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (zabs_ofNat _).eqSymm) (bounds ha hb).andE₁

#print axioms scalar_nonzero
#print axioms reciprocal_bound

end RationalDyadicRounding
end LeanProofs.IPRA.Analysis
