import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicAlgebra

/-! # Negating exponents in the cyclotomic power coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s N : PTm n}

theorem inverse_twice (t : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] rem (inverseIndex N (inverseIndex N t)) N ≐ rem t N :=
  (reflect_reverse (div_mod_at (x := t) pos).andE₂
    (div_mod_at (x := inverseIndex N t) pos).andE₂ (.eqRefl _)).eqSymm

theorem inverse_add (t j : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] rem (inverseIndex N (t+j)) N ≐ rem (inverseIndex N t + inverseIndex N j) N := by
  have e (x : PTm n) : Γ ⊢[PRAAx] inverseIndex N x + rem x N ≐ N :=
    (add_comm _ _).eqTrans (eq_add_of_le (le_of_lt (div_mod_at pos).andE₂)).eqSymm
  have sum : Γ ⊢[PRAAx] inverseIndex N t + inverseIndex N j + (rem t N + rem j N) ≐ N*one + N := by
    ipra_lc natEq (e t) + natEq (e j)
  refine rem_of_balanced_add pos (e (t+j)) sum ?_ (rem_add_mul pos one N).eqSymm
  exact (Division.rem_idempotent pos).eqTrans
    (rem_add_congr pos (Division.rem_idempotent pos).eqSymm (Division.rem_idempotent pos).eqSymm)

theorem inverse_difference (t j : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] rem (inverseIndex N (t+inverseIndex N j)) N ≐ rem (inverseIndex N t+j) N :=
  (inverse_add _ _ pos).eqTrans (rem_add_congr pos (.eqRefl _) (inverse_twice _ pos))

theorem power_twice (t h : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] power h s (inverseIndex (h+s) (inverseIndex (h+s) t)) ≐ power h s t := by
  unfold power
  ipra_rw [inverse_twice t (cycle_pos h hs)] using [RationalRowLookup.subst_image]

theorem power_difference (t j h : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] power h s (inverseIndex (h+s) (t+inverseIndex (h+s) j)) ≐
      power h s (inverseIndex (h+s) t+j) := by
  unfold power
  ipra_rw [inverse_difference t j (cycle_pos h hs)] using [RationalRowLookup.subst_image]

#print axioms power_twice
#print axioms power_difference

end LeanProofs.IPRA.Analysis.RationalCyclotomic
