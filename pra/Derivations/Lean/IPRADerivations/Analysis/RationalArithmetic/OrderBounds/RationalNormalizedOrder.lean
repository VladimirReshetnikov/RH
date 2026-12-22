import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # Comparing normalized signed fractions

Positive input denominators allow cross multiplication after normalization.
At a common denominator, the comparison reduces to the integer numerators.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNormalizedOrder

open_ipra
open PolynomialBisection (zle_scale_cancel)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compare (X Y : ZT n) (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] rationalLE (normalize X a) (normalize Y b)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat b*X) (ZT.ofNat a*Y) := by
  have clear := RationalRepresentedUpper.to_signed _ _ X Y a b zero one
    (normalize_preserves_value X a ha) (normalize_preserves_value Y b hb)
    (RationalValueBounds.upper_of_order _ _ zero one h)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right at clear
  ipra_zle zsl clear

/-- Normalizing the two fractions preserves and reflects cross multiplication. -/
theorem order_iff (X Y : ZT n) (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] Fm.iff (rationalLE (normalize X a) (normalize Y b))
      (zle (ZT.ofNat b * X) (ZT.ofNat a * Y)) := by
  refine .iffI (.impI (compare X Y a b ha.wk hb.wk Prf.hyp0)) (.impI ?_)
  exact RationalArithmetic.order_of_representations _ _ X Y a b
    (normalize_preserves_value X a ha.wk) (normalize_preserves_value Y b hb.wk)
    ha.wk hb.wk (by ipra_zle zsl Prf.hyp0)

theorem ordered (D : PTm n) (a v : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle a v) :
    Γ ⊢[PRAAx] rationalLE (normalize a D) (normalize v D) :=
  (order_iff a v D D hD hD).iffMpr (by ipra_zle 𝔞 D * zsl h)

theorem cleared_order (u v : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rationalLE (normalize u D) (normalize v D)) :
    Γ ⊢[PRAAx] zle u v :=
  zle_scale_cancel hD (compare u v D D hD hD h)

/-- A common lower bound on the smaller fraction holds for the larger one. -/
theorem lower_of_le (X Y A : ZT n) (k d : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rationalLE (normalize Y d) (normalize X k))
    (e : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (Y + ZT.ofNat d * A)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (X + ZT.ofNat k * A) := by
  have v := compare Y X d k hd hk h
  apply zle_scale_cancel hd
  ipra_zle zsl v + 𝔞 k * zsl e

theorem lower_of_neg (X A : ZT n) (k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] rationalLE (normalize (-A) one) (normalize X k)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (X + ZT.ofNat k * A) :=
  lower_of_le X (-A) A k one hk (le_refl _) h (by ipra_zle 0)

#print axioms compare
#print axioms order_iff
#print axioms cleared_order
#print axioms ordered
#print axioms lower_of_le
#print axioms lower_of_neg

end LeanProofs.IPRA.Analysis.RationalNormalizedOrder
