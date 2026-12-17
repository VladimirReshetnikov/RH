import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! # Interchange two indices in a bounded interval

The same transposition undoes the change of indices and exchanges
the two arguments of an equality test. The indices may coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.Combinatorics.IndexSwap

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t j k : PTm n}

def swap (j k t : PTm n) := sel (eqb t j) k (sel (eqb t k) j t)
ipra_subst swap [sel]

theorem swap_lt (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (ht : Γ ⊢[PRAAx] lt t N) : Γ ⊢[PRAAx] lt (swap j k t) N := by
  unfold swap
  ipra_rcases eq_or_ne t j as hit | miss with [hj,hk,ht]
  · ipra_rw [sel_one (eqb_of_eq hit)]
    exact hk
  ipra_rw [sel_zero (eqb_of_ne miss)]
  ipra_rcases eq_or_ne t k as hit | miss with [hj,ht]
  · ipra_rw [sel_one (eqb_of_eq hit)]
    exact hj
  · ipra_rw [sel_zero (eqb_of_ne miss)]
    exact ht

theorem swap_left (j k : PTm n) : Γ ⊢[PRAAx] swap j k j ≐ k := by
  unfold swap
  exact sel_one (eqb_of_eq (.eqRefl _))

theorem swap_right (j k : PTm n) : Γ ⊢[PRAAx] swap j k k ≐ j := by
  unfold swap
  ipra_rw [sel_one (eqb_of_eq (.eqRefl k))]
  ipra_rcases eq_or_ne k j as h | h
  · exact (sel_one (eqb_of_eq h)).eqTrans h
  · exact sel_zero (eqb_of_ne h)

theorem swap_congr (j k : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] swap j k x ≐ swap j k y := by
  ipra_rw [e] using [subst_swap]

theorem twice (j k t : PTm n) : Γ ⊢[PRAAx] swap j k (swap j k t) ≐ t := by
  ipra_rcases eq_or_ne t j as a | a
  · ipra_rw [a,swap_left,swap_right] using [subst_swap]
  ipra_rcases eq_or_ne t k as b | b with [a]
  · ipra_rw [b,swap_right,swap_left] using [subst_swap]
  have e : _ ⊢[PRAAx] swap j k t ≐ t :=
    (sel_zero (eqb_of_ne a)).eqTrans (sel_zero (eqb_of_ne b))
  exact (swap_congr j k e).eqTrans e

theorem off (j : PTm n) (h : Γ ⊢[PRAAx] neg (t ≐ k)) :
    Γ ⊢[PRAAx] neg (swap j k t ≐ j) := by
  refine .impI (h.wk.impE ?_)
  have u : (swap j k t ≐ j) :: Γ ⊢[PRAAx] swap j k t ≐ j := Prf.hyp0
  exact (twice j k t).eqSymm.eqTrans ((swap_congr j k u).eqTrans (swap_left j k))

theorem flip (j k : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] swap j k x ≐ y) :
    Γ ⊢[PRAAx] swap j k y ≐ x := (swap_congr j k e.eqSymm).eqTrans (twice j k x)

theorem bit (j k t l : PTm n) : Γ ⊢[PRAAx] eqb (swap j k l) t ≐ eqb (swap j k t) l := by
  ipra_rcases eq_or_ne (swap j k l) t as yes | no
  · exact (eqb_of_eq yes).eqTrans (eqb_of_eq (flip j k yes)).eqSymm
  · have h : _ ⊢[PRAAx] neg (swap j k t ≐ l) :=
      .impI (no.wk.impE (flip j k Prf.hyp0))
    exact (eqb_of_ne no).eqTrans (eqb_of_ne h).eqSymm

#print axioms swap_lt
#print axioms twice
#print axioms bit

end LeanProofs.IPRA.Combinatorics.IndexSwap
