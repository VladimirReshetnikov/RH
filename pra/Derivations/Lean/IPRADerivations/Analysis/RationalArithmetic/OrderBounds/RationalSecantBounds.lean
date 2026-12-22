import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormalizedOrder

/-! # Comparing secant slopes at an exact common scale

For consecutive points with signed heights `X, Y, Z`, consider the slope
from the first point to each of the others. If the first slope is smaller,
the drop per unit width on the first interval is at least the drop on the
second. The scale only needs to be an exact multiple of both widths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSecantBounds

open_ipra
open PolynomialBisection (zle_antisym zle_scale_cancel)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A lower bound on a scaled drop survives decreasing the secant slope. -/
theorem lower_of_secant {a b D q : PTm n} {X Y Z K E : ZT n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (scale : Γ ⊢[PRAAx] D ≐ a * q)
    (h : Γ ⊢[PRAAx] rationalLE (normalize (Y-X) a) (normalize (Z-X) b))
    (test : Γ ⊢[PRAAx] zle (ZT.ofNat b * (K-E)) (ZT.ofNat D * (X-Z))) :
    Γ ⊢[PRAAx] zle K (ZT.ofNat q * (X-Y) + E) := by
  have bound := RationalNormalizedOrder.compare _ _ _ _ ha hb h
  apply zle_scale_cancel hb
  ipra_zle zsl test + 𝔞 q * zsl bound with
    (ZT.toZ Γ Z - ZT.toZ Γ X) * natEq scale

/-- The signed drops on consecutive intervals, scaled by the same multiple. -/
theorem adjacent {a b c D p q : PTm n} {X Y Z : ZT n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] c ≐ a + b)
    (hp : Γ ⊢[PRAAx] D ≐ a * p) (hq : Γ ⊢[PRAAx] D ≐ b * q)
    (cmp : Γ ⊢[PRAAx] rationalLE (normalize (Y-X) a) (normalize (Z-X) c)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat q * (Y-Z)) (ZT.ofNat p * (X-Y)) := by
  have hc := le_trans ha (le_congr (.eqRefl _) h.eqSymm (le_add_right a b))
  have sec := RationalNormalizedOrder.compare _ _ _ _ ha hc cmp
  have lead : Γ ⊢[PRAAx] zle (ZT.ofNat a * (Y-Z)) (ZT.ofNat b * (X-Y)) := by
    ipra_zle zsl sec with (ZT.toZ Γ Y - ZT.toZ Γ X) * natEq h
  apply zle_scale_cancel (Common.one_le_mul _ _ ha hb)
  ipra_zle 𝔞 D * zsl lead with
    𝔞 b * (ZT.toZ Γ Y - ZT.toZ Γ X) * natEq hp + 𝔞 a * (ZT.toZ Γ Y - ZT.toZ Γ Z) * natEq hq

/-- If the height change and both slope bounds agree at the left endpoint,
the other endpoint and the intervening change are forced as well. -/
theorem endpoint_eq (a : PTm n) (A B U W M J K : ZT n)
    (ha : Γ ⊢[PRAAx] le one a)
    (eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a*A) (J-K))
    (left : Γ ⊢[PRAAx] ZT.eq J (M-U))
    (right : Γ ⊢[PRAAx] zle (M-W) K)
    (upper : Γ ⊢[PRAAx] zle (W-U) (ZT.ofNat a*B))
    (lower : Γ ⊢[PRAAx] zle B A) :
    Γ ⊢[PRAAx] ZT.eq K (M-W) ⋏ ZT.eq A B ⋏ ZT.eq (W-U) (ZT.ofNat a*B) := by
  refine .andI (zle_antisym ?_ right) (.andI (zle_antisym ?_ lower) (zle_antisym upper ?_))
  · ipra_zle zsl upper + 𝔞 a*zsl lower with -ZT.toZ_eq left - ZT.toZ_eq eq
  · apply zle_scale_cancel ha
    ipra_zle zsl upper + zsl right with -ZT.toZ_eq left - ZT.toZ_eq eq
  · ipra_zle zsl right + 𝔞 a*zsl lower with -ZT.toZ_eq left - ZT.toZ_eq eq

#print axioms lower_of_secant
#print axioms adjacent
#print axioms endpoint_eq

end LeanProofs.IPRA.Analysis.RationalSecantBounds
