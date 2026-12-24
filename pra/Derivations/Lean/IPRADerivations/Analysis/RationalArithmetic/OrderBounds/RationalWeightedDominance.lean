import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Core.CertificateTactics

/-! # Dominating a mixed term by a weighted square

All inequalities concern the values of arbitrary rational codes.
After clearing denominators, two squares bound the mixed term and
two products of nonnegative differences give the weighted estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalWeightedDominance

open_ipra
open LeanProofs.IPRA.IntOrder (zle_scale_cancel)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (add multiply negative order_of_representations)
open RationalGaussianEmbedding (scalarZero)
open RationalRepresentationOrder (zle_of_rationalLE_repr)
open RationalRepresentations (represents_self represents_negative represents_multiply represents_add)
open RationalSignedInteger (natCode_represents)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y r z M L : PTm n}

/-- Twice the slack in each direction is (x ± y)² + (x² − y²). -/
theorem cross_bounds (h : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x x)) :
    Γ ⊢[PRAAx] rationalLE (negative (multiply x x)) (multiply x y) ⋏
      rationalLE (multiply x y) (multiply x x) := by
  have rx := represents_self (Γ := Γ) x
  have ry := represents_self (Γ := Γ) y
  have xx := represents_multiply _ _ _ _ _ _ rx rx
  have xy := represents_multiply _ _ _ _ _ _ rx ry
  have gap := zle_of_rationalLE_repr (represents_multiply _ _ _ _ _ _ ry ry) xx h
  have dx := denominator_positive (Γ := Γ) x
  have dy := denominator_positive (Γ := Γ) y
  let u := numeratorOf x * ZT.ofNat (denominatorOf y)
  let v := numeratorOf y * ZT.ofNat (denominatorOf x)
  refine .andI ?_ ?_
  · refine order_of_representations _ _ _ _ _ _ (represents_negative _ _ _ xx) xy
      (positive_product dx dx) (positive_product dx dy) ?_
    apply zle_scale_cancel dy
    ipra_zle2 [u,v] 𝔞 (denominatorOf x) * (ZT.toZ Γ (u + v) ^ 2 + zsl gap)
  · refine order_of_representations _ _ _ _ _ _ xy xx
      (positive_product dx dy) (positive_product dx dx) ?_
    apply zle_scale_cancel dy
    ipra_zle2 [u,v] 𝔞 (denominatorOf x) * (ZT.toZ Γ (u - v) ^ 2 + zsl gap)

/-- Twice the target is (r + z)(M + L) + (r − z)(M − L). -/
theorem symmetric_nonneg
    (hz₁ : Γ ⊢[PRAAx] rationalLE (negative r) z) (hz₂ : Γ ⊢[PRAAx] rationalLE z r)
    (hl₁ : Γ ⊢[PRAAx] rationalLE (negative M) L) (hl₂ : Γ ⊢[PRAAx] rationalLE L M) :
    Γ ⊢[PRAAx] rationalLE scalarZero (add (multiply r M) (multiply z L)) := by
  have rr := represents_self (Γ := Γ) r
  have rz := represents_self (Γ := Γ) z
  have rm := represents_self (Γ := Γ) M
  have rl := represents_self (Γ := Γ) L
  have p := zle_of_rationalLE_repr (represents_negative _ _ _ rr) rz hz₁
  have q := zle_of_rationalLE_repr rz rr hz₂
  have s := zle_of_rationalLE_repr (represents_negative _ _ _ rm) rl hl₁
  have t := zle_of_rationalLE_repr rl rm hl₂
  have total := represents_add _ _ _ _ _ _ (represents_multiply _ _ _ _ _ _ rr rm)
    (represents_multiply _ _ _ _ _ _ rz rl)
  refine order_of_representations _ _ _ _ _ _ (natCode_represents zero) total (le_refl one)
    (positive_product (positive_product (denominator_positive r) (denominator_positive M))
      (positive_product (denominator_positive z) (denominator_positive L))) ?_
  ipra_zle2 zsl p * zsl s + zsl q * zsl t

theorem weighted_nonneg
    (hxy : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x x))
    (lo : Γ ⊢[PRAAx] rationalLE (negative M) L) (hi : Γ ⊢[PRAAx] rationalLE L M) :
    Γ ⊢[PRAAx] rationalLE scalarZero
      (add (multiply (multiply x x) M) (multiply (multiply x y) L)) := by
  have b := cross_bounds hxy
  exact symmetric_nonneg b.andE₁ b.andE₂ lo hi

#print axioms cross_bounds
#print axioms symmetric_nonneg
#print axioms weighted_nonneg

end LeanProofs.IPRA.Analysis.RationalWeightedDominance
