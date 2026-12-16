import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeCorank
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeParameters
import IPRADerivations.Combinatorics.WeightedTests.SpreadClearedGains

/-! # Turn a gain for a pair into the integer tests

The record uses the codimension as a label. The squared
discriminant and both squared gauges are raised to k/2. This
requires only that k is even. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {b M N n f T D G F j j' d d' x x' k i c : PTm a}

def gain (D G F T e R : PTm a) :=
  le (pw (D*(e*T*(e*T))) two) (pw R (num 4)*(G*F))

ipra_subst gain

theorem pair_bounds (p : Γ ⊢[PRAAx] parameters b M N n f)
    (hg : Γ ⊢[PRAAx] localGauge b M N n f T G j d x)
    (hh : Γ ⊢[PRAAx] localGauge b M N n f T F j' d' x')
    (hd : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] le one T)
    (g : Γ ⊢[PRAAx] gain D G F T (pw M (i*f)) (pw two (i*f)))
    (rank : Γ ⊢[PRAAx] le k (c+i+one)) :
    Γ ⊢[PRAAx] le (monus k c) (pw n (num 3)) ⋏ le D (pw (pw b (pw n (num 3)*f)) two) := by
  have left := local_bound p hg
  have right := local_bound p hh
  unfold parameters at p
  ipra_rcases p as ⟨hb,hn,hf,hm,_,_⟩
  exact corank_bound hb (le_trans (by ipra_le!) hn) hf hm hd ht left right g
    (Order.monus_le_of_le_add (by ipra_le sl rank))

theorem raised_gain (hk : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (g : Γ ⊢[PRAAx] gain D G F T (pw M (i*f)) (pw two (i*f))) :
    let a := pw D (quo k two)*(pw (pw M (k*f)) i*pw T k)
    let R := pw (pw two (k*f)) i
    Γ ⊢[PRAAx] le (a*a) (R*R*(pw G (quo k two)*pw F (quo k two))) := by
  intro a R
  unfold a R
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (cleared_gain hk g)

#print axioms pair_bounds
#print axioms raised_gain

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
