import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.IteratedMonus
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-! # Truncation at a minimum

Increasing the cap by `z` releases the smaller of the old excess
and `z`. The same identity applies with a reduced input, keeping
track of exactly what was removed below the cap. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalMinimum

open_ipra
open LeanProofs.IPRA.Foundations.IteratedMonus (monus_monus_add)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def choose (x y : PTm k) := eqb (monus x y) zero
def minimum (x y : PTm k) := meet x y
ipra_subst choose
ipra_subst minimum [meet]

theorem choose_minimum (x y : PTm k) :
    Γ ⊢[PRAAx] choose x y * x + monus one (choose x y) * y ≐ minimum x y := by
  unfold choose minimum meet
  ipra_by_cases e : monus x y ≐ zero
  · ipra_rw [eqb_of_eq e,monus_self,e,monus_zero]
    ipra_ring
  · ipra_rcases le_total x y as h | h with [e]
    · ipra_tauto with [h,e] using [le]
    · ipra_rw [eqb_of_ne e,monus_zero,Common.monus_monus_of_le h]
      ipra_ring

theorem minimum_zero_left (y : PTm k) : Γ ⊢[PRAAx] minimum zero y ≐ zero :=
  meet_left (zero_le y)

/-- The indicator of being nonzero is bounded by its argument. -/
theorem nonzero_le_self (x : PTm k) : Γ ⊢[PRAAx] le (monus one (eqb x zero)) x := by
  have z : Γ ⊢[PRAAx] eqb x zero ≐ monus one x :=
    congrMonus (.eqRefl _) ((congrAdd (monus_zero x) (zero_monus x)).eqTrans (add_zero _))
  exact le_congr (congrMonus (.eqRefl _) z.eqSymm) (.eqRefl _) (meet_le_right one x)

theorem masked_monus (a x y : PTm k) (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) :
    Γ ⊢[PRAAx] a*monus x y ≐ monus (a*x) y := by
  ipra_rcases ha as off | on
  · ipra_rw* [off,zero_mul,zero_monus]
  · ipra_rw* [on,one_mul]

theorem minimum_mono {a x : PTm k} (h : Γ ⊢[PRAAx] le a x) (y : PTm k) :
    Γ ⊢[PRAAx] le (minimum a y) (minimum x y) := by
  ipra_rcases le_total x y as l | r with [h]
  · exact le_congr (.eqRefl _) (meet_left l).eqSymm (le_trans (meet_le_left a y) h)
  · exact le_congr (.eqRefl _) (meet_right r).eqSymm (meet_le_right a y)

theorem split (x y : PTm k) :
    Γ ⊢[PRAAx] x ≐ monus x y+minimum x y :=
  eq_add_of_le (Common.monus_le_self x y)

theorem minimum_add (x y z : PTm k) :
    Γ ⊢[PRAAx] minimum x (y+z)+monus x y ≐ x+minimum (monus x y) z := by
  ipra_lc natEq (split (Γ := Γ) (monus x y) z) - natEq (split (Γ := Γ) x (y+z)) +
    natEq (monus_monus_add (Γ := Γ) x y z)

def removed (x a y : PTm k) := monus (minimum x y) (minimum a y)

ipra_subst removed

theorem minimum_removed (x a y z : PTm k) (h : Γ ⊢[PRAAx] le a x) :
    Γ ⊢[PRAAx] minimum a (y+z)+monus x y+removed x a y ≐ x+minimum (monus a y) z := by
  have gone := eq_add_of_le (minimum_mono h y)
  unfold removed
  ipra_lc natEq (minimum_add (Γ := Γ) a y z) + natEq (split (Γ := Γ) a y) -
    natEq (split (Γ := Γ) x y) - natEq gone

theorem scaled_minimum (q m x y z : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] minimum (m*x+z) (q*(m*y+z))+m*monus x (q*y) ≐
      m*x+z+minimum (m*monus x (q*y)) (monus q one*z) := by
  have e : Γ ⊢[PRAAx] q*(m*y+z) ≐ m*(q*y)+z+monus q one*z := by
    ipra_lc 𝔞 z*natEq (eq_add_of_le hq)
  have release := minimum_add (Γ := Γ) (m*x+z) (m*(q*y)+z) (monus q one*z)
  have tail := (monus_add_add (Γ := Γ) (m*x) (m*(q*y)) z).eqTrans (Common.monus_scale x (q*y) m)
  ipra_rw [tail] at release
  ipra_rw [e]
  exact release

#print axioms minimum_removed
#print axioms scaled_minimum

end LeanProofs.IPRA.Foundations.NaturalMinimum
