import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassPrice

/-! A common Euclidean envelope with total between one and exp Y
allows one additive unit for all dyadic roundings, and a factor
two for the coordinate norm. The two logarithmic units in the
ordinary mass test pay for both losses. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportBudget

open_ipra
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_two_le_one)
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (order_of_representations)
open RationalConvexSecants (multiply_natural_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalRateCeiling (top bottom fits under paid)
open TerminalRateMargin (cap)
open TerminalRateProduct (product change_scale)
open TerminalRestrictedMass (size)
open TerminalSupportEnvelope (envelope heights aggregate)
open TerminalSupportMass (count bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem charge (J Y A E : PTm n) (hJ : Γ ⊢[PRAAx] le one J)
    (src : Γ ⊢[PRAAx] under A E J (ZT.ofNat (J*Y))) :
    Γ ⊢[PRAAx] under (two*two*A) (one*one*E) J (ZT.ofNat (J*succ (succ Y))) := by
  have initial : Γ ⊢[PRAAx] under two one one (ZT.ofNat one) :=
    .andI (.andI Common.one_le_two (le_refl one)) log_two_le_one
  have dbl : Γ ⊢[PRAAx] under two one J (ZT.ofNat J) :=
    change_scale (le_refl one) hJ initial (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one]
      ring)
  exact change_scale hJ hJ (product hJ (product hJ dbl dbl) src) (by
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
    ipra_simps
    ring)

theorem rounded (a : PTm 2) (U m i X y B k A E : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (room : Γ ⊢[PRAAx] le X (unit k))
    (h : Γ ⊢[PRAAx] envelope a U m i X y B)
    (hA : Γ ⊢[PRAAx] le E A)
    (total : Γ ⊢[PRAAx] le (heights a X y*E) (A*B)) :
    Γ ⊢[PRAAx] le (two*count U m i X k*(one*one*E)) (two*two*A*unit k) := by
  have err := aggregate a U m i X y B k hb h
  apply RationalValueBounds.positive_cancel hb
  ipra_le 2*𝔞 E*sl err + 2*𝔞 (unit k)*sl total + 2*𝔞 B*𝔞 E*sl room + 2*𝔞 B*𝔞 (unit k)*sl hA

theorem cover_of_count (U m i X k A E J Y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (bound₁ : Γ ⊢[PRAAx] le (two*count U m i X k*(one*one*E)) (two*two*A*unit k))
    (src : Γ ⊢[PRAAx] under A E J (ZT.ofNat (J*Y))) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ Y)))) := by
  let z := ZT.ofNat (J*succ (succ Y))
  have up := charge J Y A E hJ src
  have bound₂ := fits _ _ _ z hJ up
  have result : Γ ⊢[PRAAx] le (two*count U m i X k*bottom J z) (top J z*unit k) := by
    apply RationalValueBounds.positive_cancel up.andE₁.andE₂
    ipra_le 𝔞 (bottom J z)*sl bound₁ + 𝔞 (unit k)*sl bound₂
  have d := (paid J z hJ).andE₁.andE₂
  refine transitive (bound U m i X k) (order_of_representations _ _ _ _ _ _
    (multiply_natural_representation two _ _ _
      (normalize_preserves_value (ZT.ofNat (count U m i X k)) _ (unit_positive k)))
    (normalize_preserves_value (ZT.ofNat (top J z)) _ d) (unit_positive k) d ?_)
  ipra_zle sl result

theorem cover (a : PTm 2) (U m i X y B k A E J Y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (hb : Γ ⊢[PRAAx] le one B) (room : Γ ⊢[PRAAx] le X (unit k))
    (h : Γ ⊢[PRAAx] envelope a U m i X y B)
    (hA : Γ ⊢[PRAAx] le E A)
    (total : Γ ⊢[PRAAx] le (heights a X y*E) (A*B))
    (src : Γ ⊢[PRAAx] under A E J (ZT.ofNat (J*Y))) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ Y)))) :=
  cover_of_count U m i X k A E J Y hJ (rounded a U m i X y B k A E hb room h hA total) src

#print axioms rounded
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportBudget
