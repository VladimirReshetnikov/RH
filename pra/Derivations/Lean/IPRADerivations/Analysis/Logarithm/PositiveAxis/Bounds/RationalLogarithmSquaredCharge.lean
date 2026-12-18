import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmColumnBudget

/-! # Logarithm bounds on a multiple of a squared radius

The rational value can vanish. For a zero input the positive
cover used by the column allowance is exactly one. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_multiply exact_bound bounded_embed_iff)
open RationalPositiveCover (positive_parts zero_parts)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D x A B m q : PTm n} {a t : ZT n}

theorem under_cover (h : Γ ⊢[PRAAx] bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (price : Γ ⊢[PRAAx] under A B D t) :
    Γ ⊢[PRAAx] under (RationalPositiveCover.top x) (RationalPositiveCover.bottom x) D t := by
  refine under_mono (RationalPositiveCover.positive x) price ?_
  ipra_cases lt_or_le zero (zabs (numeratorOf x)) as [pos,absent] with [h,ge,price]
  · have e := positive_parts pos
    ipra_rw [e.andE₁,e.andE₂,mul_comm _ A]
    exact (bounded_embed_iff x A price.andE₁.andE₂).iffMp h
  · have e := zero_parts (le_antisymm absent (zero_le _))
    ipra_rw [e.andE₁,e.andE₂,one_mul,one_mul]
    exact ge

theorem scaled_square (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (embed x) (A*m) (B*one))
    (ge : Γ ⊢[PRAAx] le B A) (price : Γ ⊢[PRAAx] under A B D a)
    (size : Γ ⊢[PRAAx] under (q*(m*m)) one D t) :
    let y := multiply (natCode q) (multiply x x)
    Γ ⊢[PRAAx] under (RationalPositiveCover.top y) (RationalPositiveCover.bottom y) D (t + (a+a)) := by
  intro y
  have hb := Common.one_le_mul _ _ price.andE₁.andE₂ (le_refl one)
  have v := bounded_product _ _ _ _ _ _ hb hb h h
  have u := exact_bound (Γ := Γ) (le_refl one) (natCode_represents q)
  ipra_rw [zabs_ofNat] at u using [subst_bounded]
  have p := product hd size (product hd price price)
  refine under_cover ?_ (Common.mul_le_mul size.andE₁.andE₁ (Common.mul_le_mul ge ge)) p
  unfold y
  ipra_rw [embed_multiply,embed_multiply x x] using [subst_bounded]
  have e := bounded_product _ _ _ _ _ _ (le_refl one) (Common.one_le_mul _ _ hb hb) u v
  have l : Γ ⊢[PRAAx] q*((A*m)*(A*m)) ≐ (q*(m*m))*(A*A) := by ipra_ring
  have r : Γ ⊢[PRAAx] one*((B*one)*(B*one)) ≐ one*(B*B) := by ipra_ring
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) l r e

#print axioms under_cover
#print axioms scaled_square

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
