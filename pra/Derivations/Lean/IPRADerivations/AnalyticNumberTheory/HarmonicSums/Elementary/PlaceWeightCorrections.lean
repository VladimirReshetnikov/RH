import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PrimeRemainderPlaceWeights
import IPRADerivations.Foundations.NaturalMinimum

/-! # Support of clipped differences of place weights

The long input has height a and the target weight V satisfies T V = a.
A surviving partner of height a takes the full excess and excludes the
offset charge. For the shorter input a positive excess is possible only
from a selected place to an unselected one. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum subst_minimum minimum_zero_left)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_left meet_le_right)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- l and r record the two surviving long inputs. The last summand
is exact even when u exceeds the cutoff. -/
theorem long_split (u a V B l r : PTm k) (hu : Γ ⊢[PRAAx] le one u)
    (hl : Γ ⊢[PRAAx] (l ≐ zero) ⋎ (l ≐ one)) (hr : Γ ⊢[PRAAx] (r ≐ zero) ⋎ (r ≐ one)) :
    Γ ⊢[PRAAx] minimum (monus (l*a) (u*V)) (u*(B+r*a)) ≐
      l*monus one r*minimum (monus a (u*V)) (u*B) + l*r*monus a (u*V) := by
  ipra_rcases hl as off | on with [hr,hu]
  · ipra_rw* [off,zero_mul,zero_monus,minimum_zero_left,zero_add] using [subst_minimum]
  ipra_rcases hr as absent | both with [on,hu]
  · ipra_rw* [on,absent,one_mul,zero_mul,monus_zero,add_zero] using [subst_minimum]
  · ipra_rw* [on,both,one_mul,monus_self,zero_mul,zero_add] using [subst_minimum]
    apply meet_left
    ipra_le sl (Common.monus_le_self a (u*V)) + 𝔞 a*sl hu + 𝔞 (u*B)

/-- The offset is charged only at a strict inequality u < T. -/
theorem long_bound (u a V B l r T : PTm k)
    (hu : Γ ⊢[PRAAx] le one u) (cap : Γ ⊢[PRAAx] T*V ≐ a)
    (hl : Γ ⊢[PRAAx] (l ≐ zero) ⋎ (l ≐ one)) (hr : Γ ⊢[PRAAx] (r ≐ zero) ⋎ (r ≐ one)) :
    Γ ⊢[PRAAx] le (minimum (monus (l*a) (u*V)) (u*(B+r*a)))
      (l*monus one r*(sg (monus T u)*(u*B)) + l*r*monus a (u*V)) := by
  refine le_congr (long_split u a V B l r hu hl hr).eqSymm (.eqRefl _)
    (Common.add_le_add (mul_le_mul_left _ ?_) (le_refl _))
  ipra_rcases lt_or_le u T as small | large with [cap]
  · ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt u T small),one_mul]
    exact meet_le_right _ _
  · have covered := le_congr cap (.eqRefl _) (mul_le_mul_right V large)
    unfold le at covered
    ipra_rw [covered,minimum_zero_left] using [subst_minimum]
    exact zero_le _

theorem short_bound (D x N b u c f m H : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hu : Γ ⊢[PRAAx] le one u) (hc : Γ ⊢[PRAAx] (c ≐ zero) ⋎ (c ≐ one))
    (hf : Γ ⊢[PRAAx] (f ≐ zero) ⋎ (f ≐ one)) :
    Γ ⊢[PRAAx] le (minimum (m*monus (placeWeight c x N b) (u*placeWeight f x N b))
      (monus u one*H)) (c*monus one f*sg (monus N (x*u))*(monus u one*H)) := by
  ipra_rcases lt_or_le (u*placeWeight f x N b) (placeWeight c x N b) as active | off
    with [hD,hx,hN,hb,div,hu,hc,hf]
  · have dir := weight_direction D x N b u c f hD hx hN hb div hu hc hf active
    have hit := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ dir.andE₂.andE₂)
    ipra_rw* [dir.andE₁,dir.andE₂.andE₁,hit,monus_zero,one_mul]
      using [subst_minimum,subst_placeWeight]
    exact meet_le_right _ _
  · unfold le at off
    ipra_rw [off,mul_zero,minimum_zero_left] using [subst_minimum]
    exact zero_le _

#print axioms long_split
#print axioms long_bound
#print axioms short_bound

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights
