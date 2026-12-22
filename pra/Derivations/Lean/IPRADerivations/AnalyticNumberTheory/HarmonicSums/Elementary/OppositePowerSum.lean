import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Foundations.NaturalMinimum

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
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at subst_positiveGaps)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum subst_minimum minimum_mono)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_left meet_le_left meet_le_right)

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

/-- One step of the geometric estimate. The cap is exact at a hit.
At a miss only monotonicity of the capped quotient is needed. -/
theorem geometric_step (q N t u v : PTm k)
    (hu : Γ ⊢[PRAAx] le one u) (growth : Γ ⊢[PRAAx] le (succ t*u) v) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeWeight q N u +
      succ t*minimum (monus q one*quo (fact N) v) (fact N))
      (succ t*minimum (monus q one*quo (fact N) u) (fact N)) := by
  have hv := le_trans (Common.one_le_mul _ _ (Common.one_le_succ t) hu) growth
  have ratio : Γ ⊢[PRAAx] le (succ t*quo (fact N) v) (quo (fact N) u) := by
    apply Division.le_quo_of_mul_le (Common.pos_of_one_le hu)
    have top := Division.mul_quo_le (x := fact N) (Common.pos_of_one_le hv)
    ipra_le 𝔞 (quo (fact N) v)*sl growth + sl top
  have clip : Γ ⊢[PRAAx] le (minimum (monus q one*quo (fact N) v) (fact N))
      (monus q one*quo (fact N) v) := meet_le_left _ _
  unfold oppositeWeight
  ipra_rcases eq_or_ne (rem (u+one) q) zero as hit | miss with [hu,ratio,clip]
  · have atLeast := dvd_le_of_pos (d := q) (x := u+one) hit (Common.pos_of_one_le (le_add_left one u))
    have low := Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_comm u one) atLeast)
    have fits := le_trans (mul_le_mul_right (quo (fact N) u) low)
      (Division.mul_quo_le (Common.pos_of_one_le hu))
    have full : _ ⊢[PRAAx] minimum (monus q one*quo (fact N) u) (fact N) ≐
        monus q one*quo (fact N) u := meet_left fits
    ipra_rw [full,eqb_of_eq hit,one_mul]
    ipra_le 𝔞 (t*monus q one*quo (fact N) u)*sl (Common.sg_le_one (monus N u)) +
      𝔞 (monus q one)*sl ratio + 𝔞 (succ t)*sl clip
  · have smaller := le_trans (mul_le_mul_right (quo (fact N) v) (Common.one_le_succ t)) ratio
    have mono := minimum_mono (mul_le_mul_left (monus q one)
      (le_congr (one_mul _) (.eqRefl _) smaller)) (fact N)
    ipra_rw* [eqb_of_ne miss,zero_mul,mul_zero,zero_add]
    exact mul_le_mul_left _ mono

private theorem power_step (p q N t s i : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s)) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeWeight q N (pw p (succ (s*i))) +
      succ t*minimum (monus q one*quo (fact N) (pw p (succ (s*succ i)))) (fact N))
      (succ t*minimum (monus q one*quo (fact N) (pw p (succ (s*i)))) (fact N)) := by
  apply geometric_step _ _ _ _ _ (pw_one_le hp _)
  have e : Γ ⊢[PRAAx] succ (s*succ i) ≐ succ (s*i)+s := by ipra_ring
  have next := (congrAp2 powF e (.eqRefl p)).eqTrans (pw_add p (succ (s*i)) s)
  exact le_congr (mul_comm _ _) next.eqSymm (mul_le_mul_left _ rate)

private theorem prefix_bound (p q N t s E r : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s))
    (gaps : Γ ⊢[PRAAx] E ≐ positiveGaps s r) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeSum p q N E r +
      succ t*minimum (monus q one*quo (fact N) (pw p (succ (s*r)))) (fact N)) (succ t*fact N) := by
  unfold oppositeSum
  ipra_induct_upto r (le_QF _ _) using [subst_parameters,subst_minimum,pw,quo,fact,subst_ap2]
  · ipra_rw [sum_zero,mul_zero,zero_add]
    exact mul_le_mul_left _ (meet_le_right _ _)
  · ipra_step [ih,hi] with [hp,rate,gaps]
      using [subst_parameters,subst_minimum,subst_positiveGaps,pw,quo,fact,subst_ap2]
    ipra_scope i sh Δ shifting [p,q,N,t,s,r]
    have e := (entry_congr gaps (.eqRefl i)).eqTrans (positive_gap_at s' r' i hi)
    have step := power_step p' q' N' t' s' i hp rate
    ipra_rw [sum_succ',opposite_at,e] using [subst_oppositeWeight,pw,subst_ap2]
    ipra_rw [mul_add,add_assoc]
    exact le_trans (add_le_add_left _ step) ih

/-- Use t = p^s − 1 for the full ratio, or t = 1 for a uniform factor two. -/
theorem geometric (p q N t s r : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s)) :
    Γ ⊢[PRAAx] le (t*monus q one*oppositeSum p q N (positiveGaps s r) r) (succ t*fact N) :=
  le_trans (le_add_right _ _) (prefix_bound p q N t s _ r hp rate (.eqRefl _))

#print axioms opposite_at
#print axioms excess_cap
#print axioms sum_zero_of_no_hit
#print axioms geometric_step
#print axioms geometric

end LeanProofs.IPRA.AnalyticNumberTheory.OppositePowerSum
