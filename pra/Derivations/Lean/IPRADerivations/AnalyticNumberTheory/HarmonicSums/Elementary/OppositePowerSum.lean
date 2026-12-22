import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.GeometricQuotientSum

/-! # Reciprocal weights of powers congruent to minus one

Only powers u < N with q dividing u+1 contribute. At a hit, q−1 ≤ u,
so the scaled quotient (q−1)⌊N!/u⌋ is at most N!. Capping the quotient
at N! lets the same telescoping argument start before the first hit.
The stride controls the geometric ratio independently of the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.OppositePowerSum

open_ipra
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum subst_minimum)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum (allowed subst_allowed)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def oppositeWeight (q N u : PTm k) :=
  eqb (rem (u+one) q) zero * sg (monus N u) * quo (fact N) u
ipra_subst oppositeWeight [sg,rem,quo,fact,subst_ap2]

def parameters (p q N E : PTm k) := pairT (pairT p q) (pairT N E)
ipra_subst parameters

def oppositeBody : PTm 2 :=
  let v := fstT (var 1)
  let w := sndT (var 1)
  oppositeWeight (sndT v) (fstT w) (pw (fstT v) (entry (sndT w) (var 0)))

def oppositeSum (p q N E r : PTm k) :=
  ap2 (sumF oppositeBody) r (parameters p q N E)
ipra_subst oppositeSum [subst_parameters]

theorem opposite_at (p q N E a : PTm k) :
    Γ ⊢[PRAAx] inst2 oppositeBody a (parameters p q N E) ≐
      oppositeWeight q N (pw p (entry E a)) := by
  ipra_eval [oppositeBody,parameters,subst_oppositeWeight,pw,subst_ap2,subst_entry]

theorem excess_cap {N u a V : PTm k} (cover : Γ ⊢[PRAAx] le a (N*V)) :
    Γ ⊢[PRAAx] le (monus a (u*V)) (sg (monus N u)*a) := by
  ipra_rcases lt_or_le u N as small | large with [cover]
  · ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt u N small),one_mul]
    exact Common.monus_le_self _ _
  · have off := le_trans cover (mul_le_mul_right V large)
    unfold le at off
    ipra_rw [off]
    exact zero_le _

theorem weight_zero (q N u : PTm k)
    (miss : Γ ⊢[PRAAx] lt u N ⟶ neg (dvd q (u+one))) :
    Γ ⊢[PRAAx] oppositeWeight q N u ≐ zero := by
  unfold oppositeWeight
  ipra_rcases lt_or_le u N as active | far with [miss]
  · ipra_rw* [eqb_of_ne (miss.impE active),zero_mul]
  · ipra_rw* [(Common.congrSg far).eqTrans sg_zero,mul_zero,zero_mul]

theorem sum_zero_of_no_hit (p q N E r : PTm k)
    (miss : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      lt (pw (Syn.shift p) (entry (Syn.shift E) (var 0))) (Syn.shift N) ⟶
      neg (dvd (Syn.shift q) (pw (Syn.shift p) (entry (Syn.shift E) (var 0))+one)))) :
    Γ ⊢[PRAAx] oppositeSum p q N E r ≐ zero := by
  refine sum_zero_of_bounded oppositeBody (parameters p q N E) r ?_
  ipra_enter [ha] using [subst_parameters]
  exact (opposite_at _ _ _ _ _).eqTrans (weight_zero _ _ _ (miss.allOpen.wk.impE ha))

theorem opposite_le (q N u : PTm k) :
    Γ ⊢[PRAAx] le (oppositeWeight q N u) (quo (fact N) u) := by
  have bound := Common.mul_le_mul (Γ := Γ) (Common.eqb_le_one (rem (u+one) q) zero)
    (Common.sg_le_one (monus N u))
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (quo (fact N) u) bound)

private theorem eligible (q N u : PTm k) :
    Γ ⊢[PRAAx] allowed (fact N) one (monus q one) one u (oppositeWeight q N u) := by
  unfold allowed oppositeWeight
  ipra_rcases eq_or_ne (rem (u+one) q) zero as hit | miss
  · have atLeast := dvd_le_of_pos (d := q) (x := u+one) hit (Common.pos_of_one_le (le_add_left one u))
    have low := Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_comm u one) atLeast)
    refine .orI₂ (.andI (le_congr (.eqRefl _) (one_mul u).eqSymm low) ?_)
    ipra_rw [eqb_of_eq hit,one_mul]
    exact mul_le_mul_right _ (Common.sg_le_one _)
  · exact .orI₁ (by ipra_rw* [eqb_of_ne miss,zero_mul])

/-- Use t = p^s − 1 for the full ratio, or t = 1 for a uniform factor two. -/
theorem geometric_step (q N t u v : PTm k)
    (hu : Γ ⊢[PRAAx] le one u) (growth : Γ ⊢[PRAAx] le (succ t*u) v) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeWeight q N u +
      succ t*minimum (monus q one*quo (fact N) v) (fact N))
      (succ t*minimum (monus q one*quo (fact N) u) (fact N)) := by
  have e := Algebra.FiniteSeries.GeometricQuotientSum.quotient_step _ _ _ _ _ _ _ _ hu growth
    (eligible q N u)
  ipra_rw [Common.mul_one_right,one_mul] at e using [subst_minimum]
  exact e

theorem geometric (p q N t s r : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s)) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeSum p q N (positiveGaps s r) r) (succ t*fact N) := by
  refine le_congr (.eqRefl _) (congrMul (Common.mul_one_right _) (one_mul _))
    (LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum.sum_le oppositeBody
      (parameters p q N (positiveGaps s r)) (fact N) one (monus q one) one p s t r hp rate ?_)
  ipra_enter [hi] using [subst_parameters,subst_positiveGaps,fact,subst_ap2]
  ipra_rw [opposite_at,positive_gap_at _ _ _ hi] using [subst_allowed,subst_oppositeWeight,pw,subst_ap2]
  exact eligible _ _ _

#print axioms opposite_at
#print axioms excess_cap
#print axioms sum_zero_of_no_hit
#print axioms geometric_step
#print axioms geometric

end LeanProofs.IPRA.AnalyticNumberTheory.OppositePowerSum
