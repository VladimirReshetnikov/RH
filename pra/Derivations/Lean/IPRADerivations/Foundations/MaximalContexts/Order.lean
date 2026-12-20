import IPRADerivations.Foundations.MaximalContexts.Closure
import IPRADerivations.Core.IntOrder

/-! Strict and weak comparisons in a maximal consistent arithmetic context. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.MaximalContexts

open_ipra

variable {n : ℕ} {T : Set (Fm PTm n)}

/-- The reversed weak comparison may use provably equal representatives. -/
theorem lt_iff_not_le_of_eq (max : Maximal Consistent T) {a b c d : PTm n}
    (hc : ([] : List (Fm PTm n)) ⊢[PRAAx] c ≐ b)
    (hd : ([] : List (Fm PTm n)) ⊢[PRAAx] d ≐ a) :
    lt a b ∈ T ↔ le c d ∉ T := by
  constructor
  · intro pos bound
    exact max.1 (ipra_uses [pos, bound])
      (lt_irrefl a _ (lt_of_lt_of_le Prf.hyp0 (le_congr hc.wk.wk hd.wk.wk Prf.hyp1)))
  · intro off
    exact (split max (close max .nil (lt_or_le a b))).resolve_right fun h =>
      off (close max (ipra_uses [h]) (le_congr hc.eqSymm.wk hd.eqSymm.wk Prf.hyp0))

theorem lt_iff_not_le (max : Maximal Consistent T) (a b : PTm n) :
    lt a b ∈ T ↔ le b a ∉ T :=
  lt_iff_not_le_of_eq max (.eqRefl _) (.eqRefl _)

/-- The positive coordinate dominates precisely when the signed term cannot be nonpositive. -/
theorem positive_iff_not_nonpos (max : Maximal Consistent T) (z : ZT n) :
    lt z.neg z.pos ∈ T ↔ zle z (ZT.ofNat zero) ∉ T :=
  lt_iff_not_le_of_eq max (add_zero z.pos) (zero_add z.neg)

#print axioms positive_iff_not_nonpos
#print axioms lt_iff_not_le_of_eq
#print axioms lt_iff_not_le

end LeanProofs.IPRA.Foundations.MaximalContexts
