import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.SubstCommand

/-! # Rectangular addresses ordered by a positive grade

Store the grade minus one above an address and a word. Each grade
occupies one contiguous block of J·W positions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GradedBox

open_ipra
open FiniteSetExponential (pair_lt pair_fst pair_snd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J W v s j i : PTm n}

def limit (J W v : PTm n) := v * (J*W)
def pack (J W s j i : PTm n) := pred s * (J*W) + (j*W+i)
def grade (J W z : PTm n) := succ (quo z (J*W))
def addr (J W z : PTm n) := quo (rem z (J*W)) W
def word (J W z : PTm n) := rem (rem z (J*W)) W

ipra_subst limit
ipra_subst pack
ipra_subst grade [quo]
ipra_subst addr [quo,rem]
ipra_subst word [rem]

theorem pack_lt (hs : Γ ⊢[PRAAx] le one s) (cap : Γ ⊢[PRAAx] le s v)
    (hj : Γ ⊢[PRAAx] lt j J) (hi : Γ ⊢[PRAAx] lt i W) :
    Γ ⊢[PRAAx] lt (pack J W s j i) (limit J W v) :=
  pair_lt (i := pred s) (le_congr (Common.pos_of_one_le hs) (.eqRefl _) cap) (pair_lt hj hi)

theorem unpack_pack (hs : Γ ⊢[PRAAx] le one s)
    (hj : Γ ⊢[PRAAx] lt j J) (hi : Γ ⊢[PRAAx] lt i W) :
    let z := pack J W s j i
    Γ ⊢[PRAAx] (grade J W z ≐ s) ⋏ (addr J W z ≐ j) ⋏ (word J W z ≐ i) := by
  have low := pair_lt hj hi
  have hb := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) low)
  have hw := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)
  have row := pair_snd (i := pred s) hb low
  exact .andI ((congrSucc (pair_fst (i := pred s) hb low)).eqTrans (Common.pos_of_one_le hs).eqSymm)
    (.andI ((congrAp2 quoF row (.eqRefl W)).eqTrans (pair_fst hw hi))
      ((congrAp2 remF row (.eqRefl W)).eqTrans (pair_snd hw hi)))

/-- Reconstruction uses only division with remainder, valid even at zero width. -/
theorem pack_unpack (J W z : PTm n) :
    Γ ⊢[PRAAx] pack J W (grade J W z) (addr J W z) (word J W z) ≐ z := by
  have join (a b : PTm n) : Γ ⊢[PRAAx] quo a b * b + rem a b ≐ a :=
    (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (div_mod_eq a b).eqSymm
  exact (congrAdd (congrMul (pred_succ _) (.eqRefl (J*W)))
    (join (rem z (J*W)) W)).eqTrans (join z (J*W))

#print axioms subst_limit
#print axioms subst_pack
#print axioms subst_grade
#print axioms subst_addr
#print axioms subst_word
#print axioms pack_lt
#print axioms unpack_pack
#print axioms pack_unpack

end LeanProofs.IPRA.Foundations.GradedBox
