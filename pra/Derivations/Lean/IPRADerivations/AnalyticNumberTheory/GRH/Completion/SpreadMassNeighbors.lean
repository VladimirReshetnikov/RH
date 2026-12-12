import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselLift

/-!
# Finite neighbor route to the one-sided mass estimate

Fix rank n=i+1 and a prime p splitting completely into f pairs of
places in the CM field. At each pair the reduction of a self-dual
lattice L modulo p² has two dual factors over R=ℤ/p². A vector v
of norm p² gives (x,y) with x·y=0 in R. Take the cyclic submodule
S=Rx, including S=0 and order-p submodules. The proposed neighbor
is p⁻¹ times the preimage of S ⊕ S⊥ at these pairs, equal to L away
from p. The intended marked vector is v/p.

For the reverse construction the expected local label is a kernel
of one functional over R. The candidate number of labels per pair
is 1+(1+p^i)(p^(i+1)−1)/(p−1). The three pieces are zero, a line
modulo p, and a primitive line modulo p². The latter has p^i lifts
per line modulo p. The f labels are to be encoded by mixed radix.

This file bounds the *integer budget* for those labels. It does
not construct the split reduction, show that the preimage is a
self-dual lattice in the required genus, classify its reverse
kernels, or produce the transport codes for the marked orbits.
Those are separate requirements for applying the finite count.
The other input will be a lower bound on representation counts of
p² for a sufficiently large split prime. No assertion of a
pointwise lower bound for norm one is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassNeighbors

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lines (p i : PTm n) := quo (pred (pw p (succ i))) (pred p)

def localCount (p i : PTm n) := one+(one+pw p i)*lines p i

def degree (p i f : PTm n) := pw (localCount p i) f

def shellScale (p i f : PTm n) := pw p (two*i*f)

ipra_subst lines
ipra_subst localCount
ipra_subst degree
ipra_subst shellScale

private theorem numerical (a s c : PTm n) (hs : Γ ⊢[PRAAx] le (succ a) s)
    (hc : Γ ⊢[PRAAx] le (succ (a*c)) (s*succ a)) :
    Γ ⊢[PRAAx] le (a*(one+(one+s)*c)) ((a+two)*(s*s)) := by
  ipra_le (1+𝔞 s)*(sl hs+sl hc)+2

theorem local_bound (p i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] le (pred p*localCount p i) ((pred p+two)*(pw p i*pw p i)) := by
  have e := Common.pos_of_two_le hp
  have pos : Γ ⊢[PRAAx] le one (pred p) :=
    Order.le_of_lt_succ (le_congr (.eqRefl _) e hp)
  have size := pw_one_le (le_trans Common.one_le_two hp) (succ i)
  have read := (Common.pos_of_one_le size).eqSymm.eqTrans
    ((pw_succ p i).eqTrans (congrMul (.eqRefl _) e))
  have q := Division.mul_quo_le (x := pred (pw p (succ i))) (Common.pos_of_one_le pos)
  exact numerical (pred p) (pw p i) (lines p i)
    (le_congr e (.eqRefl _) (le_base_pw hi))
    (le_congr (.eqRefl _) read (Common.succ_le_succ q))

theorem positive (p i f : PTm n) : Γ ⊢[PRAAx] le one (degree p i f) :=
  pw_one_le (le_add_right _ _) _

/-- Provided p ≥ 4f+1, the entire reverse-label budget costs at
most a factor two over the natural square-shell scale p^(2if). -/
theorem allowance (p i f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le one i) (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p) :
    Γ ⊢[PRAAx] le (degree p i f) (two*shellScale p i f) := by
  have e := Common.pos_of_two_le hp
  have pos : Γ ⊢[PRAAx] le one (pred p) :=
    Order.le_of_lt_succ (le_congr (.eqRefl _) e hp)
  have fit : Γ ⊢[PRAAx] le (two*f*two) (pred p) :=
    le_congr (by ipra_ring) (.eqRefl _) (Order.le_of_lt_succ (le_congr (.eqRefl _) e room))
  have close := SpreadBesselLift.lifted (pred p) two f pos fit
  have d := pw_le_pw f (local_bound p i hp hi)
  unfold degree shellScale
  apply Common.mul_cancel_le (pw_one_le pos f)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) d) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (pw p i*pw p i) f) close)

#print axioms allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassNeighbors
