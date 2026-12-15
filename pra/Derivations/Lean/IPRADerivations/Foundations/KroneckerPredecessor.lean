import IPRADerivations.Foundations.KroneckerDecrement

/-! # Removing a letter from a degree-bounded word

In radix d+1 the predecessor at an occupied position has degree one
less. Its other digits are unchanged, including when d is the degree
of the original word. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.KroneckerEncoding

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode subst_decode word word_of_counts)
open private degreeBody degree_body_at exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitAt (d N a i : PTm n) := entry (decode (succ d) a N) i
ipra_subst digitAt [subst_entry,subst_decode]

def active (d N a i : PTm n) := monus one (eqb (digitAt d N a i) zero)
ipra_subst active [subst_eqb,subst_digitAt]

def lower (d a i : PTm n) := monus a (pw (succ d) i)
ipra_subst lower

theorem digit_bound (d N a i k : PTm n) (w : Γ ⊢[PRAAx] word d N a k)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (digitAt d N a i) k := by
  unfold digitAt
  rw [← degree_body_at]
  exact le_congr (.eqRefl _) w.andE₂ (term_le_sum _ hi)

#print axioms digit_bound

theorem active_of_pos (d N a i : PTm n) (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] active d N a i ≐ one :=
  Common.eqb_compl_one_of_ne (.impI (lt_irrefl zero _
    (le_congr (.eqRefl _) Prf.hyp0 pos.wk)))

theorem active_of_zero (d N a i : PTm n) (z : Γ ⊢[PRAAx] digitAt d N a i ≐ zero) :
    Γ ⊢[PRAAx] active d N a i ≐ zero :=
  Common.eqb_compl_zero_of_eq z

theorem lower_add (d N a i k : PTm n) (w : Γ ⊢[PRAAx] word d N a (succ k))
    (_room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] lower d a i + pw (succ d) i ≐ a := by
  have e := exponent_body_at (Γ := Γ) (decode (succ d) a N) (succ d) i
  have small := le_congr e w.andE₁ (term_le_sum _ hi)
  have le := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ pos)) small
  exact (add_comm _ _).eqTrans (eq_add_of_le le).eqSymm

#print axioms active_of_pos
#print axioms active_of_zero
#print axioms lower_add

theorem lower_word (d N a i k : PTm n) (w : Γ ⊢[PRAAx] word d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] word d N (lower d a i) k := by
  let A := decode (succ d) a N
  refine word_of_counts (subtractAt A N i) _ _ _ _ ?_ ?_
    (le_trans (le_succ_self _) room)
  · exact add_right_cancel ((subtract_exponent _ _ _ _ hi pos).eqTrans
      (w.andE₁.eqTrans (lower_add _ _ _ _ _ w room hi pos).eqSymm))
  · exact add_right_cancel ((subtract_degree _ _ _ hi pos).eqTrans
      (w.andE₂.eqTrans (show Γ ⊢[PRAAx] succ k ≐ k + one by ipra_ring)))

theorem digit_lower_same (d N a i k : PTm n) (w : Γ ⊢[PRAAx] word d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) :
    Γ ⊢[PRAAx] succ (digitAt d N (lower d a i) i) ≐ digitAt d N a i := by
  have inc := digit_of_add _ _ _ _ _ _ _ (lower_word _ _ _ _ _ w room hi pos) room hi
    (lower_add _ _ _ _ _ w room hi pos) hi
  refine Prf.eqTrans ?_ inc.eqSymm
  ipra_rw [eqb_of_eq (.eqRefl i)]
  unfold digitAt
  ipra_ring

theorem digit_lower_other (d N a i k j : PTm n) (w : Γ ⊢[PRAAx] word d N a (succ k))
    (room : Γ ⊢[PRAAx] le (succ k) d) (hi : Γ ⊢[PRAAx] lt i N)
    (pos : Γ ⊢[PRAAx] le one (digitAt d N a i)) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] digitAt d N (lower d a i) j ≐ digitAt d N a j := by
  have inc := digit_of_add _ _ _ _ _ _ _ (lower_word _ _ _ _ _ w room hi pos) room hi
    (lower_add _ _ _ _ _ w room hi pos) hj
  exact (add_zero _).eqSymm.eqTrans ((congrAdd (.eqRefl _)
    (eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))).eqSymm).eqTrans inc.eqSymm)

#print axioms lower_word
#print axioms digit_lower_same
#print axioms digit_lower_other

end LeanProofs.IPRA.Foundations.KroneckerEncoding
