import IPRADerivations.Foundations.KroneckerDegrees
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics

/-! # Packing an exponent word together with its total degree -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One block for each degree, with every exponent written in radix d+1. -/
def wordBlock (d U : PTm n) := pw (succ d) U
ipra_subst wordBlock [pw]

def wordLength (d U : PTm n) := wordBlock d U * succ d
ipra_subst wordLength [subst_wordBlock]

def wordIndex (d U e k : PTm n) := wordBlock d U * k + e
ipra_subst wordIndex [subst_wordBlock]

theorem word_block_pos (d U : PTm n) :
    Γ ⊢[PRAAx] wordBlock d U ≐ succ (pred (wordBlock d U)) :=
  Common.pos_pw (Common.succ_pos d) U

theorem word_index_zero (d U : PTm n) : Γ ⊢[PRAAx] wordIndex d U zero zero ≐ zero :=
  (add_zero _).eqTrans (mul_zero _)

theorem word_index_add (d U e f k l : PTm n) :
    Γ ⊢[PRAAx] wordIndex d U e k + wordIndex d U f l ≐ wordIndex d U (e+f) (k+l) := by
  unfold wordIndex
  ipra_ring

theorem word_index_read (d U e k : PTm n)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d) :
    let B := wordBlock d U
    let i := wordIndex d U e k
    Γ ⊢[PRAAx] (quo i B ≐ k) ⋏ (rem i B ≐ e) :=
  div_mod_unique_at (word_block_pos d U) (.eqRefl _) (word_bound _ _ _ _ w hk)

theorem word_index_lt (d U e k : PTm n)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] lt (wordIndex d U e k) (wordLength d U) :=
  Division.lt_mul_of_quo_lt (word_block_pos _ _)
    (lt_congr (word_index_read _ _ _ _ w hk).andE₁.eqSymm (.eqRefl _) (Common.lt_succ_of_le hk))

/-- Even before checking the exponent digits, any retained address has
total degree at most d. No bound on the low part e is needed. -/
theorem word_index_room (d U e k : PTm n)
    (hi : Γ ⊢[PRAAx] lt (wordIndex d U e k) (wordLength d U)) :
    Γ ⊢[PRAAx] le k d :=
  Common.le_of_lt_succ (Order.lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_add_right _ _) hi))

theorem word_index_unique (d U e f k l : PTm n)
    (we : Γ ⊢[PRAAx] word d U e k) (wf : Γ ⊢[PRAAx] word d U f l)
    (hk : Γ ⊢[PRAAx] le k d) (hl : Γ ⊢[PRAAx] le l d)
    (same : Γ ⊢[PRAAx] wordIndex d U e k ≐ wordIndex d U f l) :
    Γ ⊢[PRAAx] (k ≐ l) ⋏ (e ≐ f) :=
  euclid_unique same (word_bound _ _ _ _ we hk) (word_bound _ _ _ _ wf hl)

#print axioms word_block_pos
#print axioms word_index_zero
#print axioms word_index_add
#print axioms word_index_read
#print axioms word_index_lt
#print axioms word_index_room
#print axioms word_index_unique

end LeanProofs.IPRA.Algebra.FiniteSeries
