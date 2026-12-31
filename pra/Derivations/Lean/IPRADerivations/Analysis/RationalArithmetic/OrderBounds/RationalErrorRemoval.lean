import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # Removing a rational error at a finite precision

If a exceeds b, the gap is at least the reciprocal product of
their decoded denominators. Thus one comparison with an error
of size C w / Q suffices. The precision depends only on the
original quantities and never on intermediate denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 860000

namespace LeanProofs.IPRA.Analysis.RationalErrorRemoval

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArgmin (rationalLE denominator_positive)
open RationalArithmetic (add multiply)
open RationalRepresentations (represents_self represents_add represents_multiply)
open RationalRepresentedUpper (left right to_signed from_signed)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper crossLeft upper_of_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b w C Q : PTm n}

theorem exact_of_upper (h : Γ ⊢[PRAAx] upper a b C Q)
    (fine : Γ ⊢[PRAAx] lt (C*denominatorOf a*denominatorOf b) Q) :
    Γ ⊢[PRAAx] rationalLE a b := by
  refine .orE (lt_or_le (crossLeft b a) (crossLeft a b)) ?_ .hyp0
  ipra_branch gap with [h,fine]
  refine le_lt_absurd _ h ?_
  unfold lt at gap fine ⊢
  ipra_le 𝔞 Q*sl gap + sl fine

theorem weighted_upper (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] rationalLE a (add b (multiply (fraction C Q) w))) :
    Γ ⊢[PRAAx] upper a b (C*(numeratorOf w).pos) (Q*denominatorOf w) := by
  have prod := represents_multiply _ _ _ _ _ _ (fraction_represents C Q hq) (represents_self w)
  have sum := represents_add _ _ _ _ _ _ (represents_self b) prod
  have raw := to_signed _ _ _ _ _ _ zero one (represents_self a) sum
    (upper_of_order _ _ _ _ h)
  refine from_signed _ _ _ _ _ _ _ _ (denominator_positive _) (denominator_positive _)
    (represents_self a) (represents_self b) ?_
  have num : ZT.toZ Γ (numeratorOf w) = 𝔞 ((numeratorOf w).pos) - 𝔞 ((numeratorOf w).neg) := rfl
  ipra_zle [left,right,num] zsl raw + 𝔞 (C*denominatorOf a*denominatorOf b*(numeratorOf w).neg)

def precision (a b w C : PTm n) :=
  succ (C*(numeratorOf w).pos*denominatorOf a*denominatorOf b)

theorem exact_at_precision (a b w C : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE a (add b (multiply (fraction C (precision a b w C)) w))) :
    Γ ⊢[PRAAx] rationalLE a b := by
  refine exact_of_upper (weighted_upper (Common.one_le_succ _) h) ?_
  exact le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (precision a b w C) (denominator_positive w))

#print axioms exact_of_upper
#print axioms weighted_upper
#print axioms exact_at_precision

end LeanProofs.IPRA.Analysis.RationalErrorRemoval
