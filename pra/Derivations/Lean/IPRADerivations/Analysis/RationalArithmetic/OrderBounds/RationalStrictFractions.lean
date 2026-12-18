import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Core.InductTactics

/-! # Strict comparison after normalization of two natural fractions -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalValueBounds

open_ipra
open GaussianRationalMetric (comparison_to_cleared)
open RationalArithmetic (represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c d u v : PTm n}

theorem strict_of_representations (hu : Γ ⊢[PRAAx] represents u (ZT.ofNat a) b)
    (hv : Γ ⊢[PRAAx] represents v (ZT.ofNat c) d)
    (h : Γ ⊢[PRAAx] lt (a*d) (c*b)) :
    Γ ⊢[PRAAx] lt (crossLeft u v) (crossLeft v u) := by
  ipra_cases (lt_or_le (crossLeft u v) (crossLeft v u)) as [good,back] with [hu,hv,h]
  · exact good
  have bad := comparison_to_cleared _ _ _ _ _ _ hv hu back
  exact lt_zero_absurd _ (show _ ⊢[PRAAx] lt zero zero by ipra_le sl h + sl bad)

theorem strict_fractions (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] lt (a*d) (c*b)) :
    let u := normalize (ZT.ofNat a) b
    let v := normalize (ZT.ofNat c) d
    Γ ⊢[PRAAx] lt (crossLeft u v) (crossLeft v u) :=
  strict_of_representations (normalize_preserves_value _ _ hb) (normalize_preserves_value _ _ hd) h

#print axioms strict_of_representations
#print axioms strict_fractions

end LeanProofs.IPRA.Analysis.RationalValueBounds
