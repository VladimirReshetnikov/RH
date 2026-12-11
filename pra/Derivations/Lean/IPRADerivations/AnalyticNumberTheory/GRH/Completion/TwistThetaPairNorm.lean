import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReflectedJacobiBound

/-! The norm of a collapsed theta pair is paid by the two coefficient
radii and the computed magnitude of the literal reflected prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNorm

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code)
open RationalGaussianEmbedding (native embed_from_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalReciprocal (bounded_product bounded_product_one_right)
open GaussianRationalConjugation (point point_bound)
open TwistThetaPairExpansion (signedPoint)
open TwistThetaCharacterFold (coefficient pairWeight)
open TwistSquarePairIndex (leftIndex rightIndex)
open TwistOddPartSquare (oddPart)
open TwistReflectedJacobiBound (magnitude)
open AbsDiff (absd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem signed_square (p q : PTm n) :
    Γ ⊢[PRAAx] normSq (native (⟨p, q⟩ : ZT n)) ≐ absd p q*absd p q := by
  let d := absd p q
  ipra_rcases (le_total p q) as small | large
  · have sign : (le p q :: Γ) ⊢[PRAAx] ZT.eq (⟨p, q⟩ : ZT n) (-ZT.ofNat d) := by
      change (le p q :: Γ) ⊢[PRAAx] p+d ≐ zero+q
      have vanish : (le p q :: Γ) ⊢[PRAAx] monus p q ≐ zero := small
      dsimp only [d, absd]
      ipra_rw [vanish, zero_add (monus q p), zero_add q]
      exact (eq_add_of_le small).eqSymm
    apply deriveNat
    simp only [native, normSq_code, ZT.toZ_eq sign, ZT.toZ_neg, ZT.toZ_ofNat]
    dsimp only [d, absd]
    ipra_simps
    ring
  · have sign : (le q p :: Γ) ⊢[PRAAx] ZT.eq (⟨p, q⟩ : ZT n) (ZT.ofNat d) := by
      change (le q p :: Γ) ⊢[PRAAx] p+zero ≐ d+q
      have vanish : (le q p :: Γ) ⊢[PRAAx] monus q p ≐ zero := large
      dsimp only [d, absd]
      ipra_rw [vanish, add_zero p, add_zero (monus p q)]
      exact (eq_add_of_le large).eqTrans (add_comm _ _)
    apply deriveNat
    simp only [native, normSq_code, ZT.toZ_eq sign, ZT.toZ_ofNat]
    dsimp only [d, absd]
    ipra_simps
    ring

theorem signed_point_bound (p q : PTm n) : Γ ⊢[PRAAx] bounded (signedPoint p q) (absd p q) one := by
  let g := native (⟨p, q⟩ : ZT n)
  have rep := embed_from_representation (Γ := Γ) _ (⟨p, q⟩ : ZT n) one
    (normalize_preserves_value _ _ (le_refl one))
  refine bounded_of_cleared (signedPoint p q) g one (absd p q) one (le_refl one) (le_refl one) rep ?_
  ipra_rw [signed_square p q]
  exact le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)

/-- Pair norm with the exact magnitude term used in both exponent-cleared
bounds, and independently specified bounds on the two coefficient samples. -/
theorem pair_weight_bound (f : PTm 2) (N X j x A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (first : Γ ⊢[PRAAx] bounded (inst2 f (quo j N) x) A B)
    (second : Γ ⊢[PRAAx] bounded (inst2 f (rem j N) x) C D) :
    Γ ⊢[PRAAx] bounded (pairWeight f N X j x)
      (A*C*magnitude X (oddPart (leftIndex N j*rightIndex N j))) (B*D) := by
  have weights : Γ ⊢[PRAAx] bounded (coefficient f N j x) (A*C) (B*D) :=
    bounded_product _ _ A B C D hB hD first (point_bound _ _ _ hD second)
  exact bounded_product_one_right (Common.one_le_mul B D hB hD) weights (signed_point_bound _ _)

#print axioms pair_weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPairNorm
