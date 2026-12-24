import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.SubstCommand

/-! # A positive index and a zero-based word in one bounded address

The low digit stores r − 1. Reading the index therefore always gives
a value from 1 to C when C is positive, even outside the address box. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PositiveRadixPair

open_ipra
open FiniteSetExponential (pair_lt pair_fst pair_snd pair_eta fst_lt snd_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C N x r z C' x' r' z' : PTm n}

def index (C x : PTm n) := succ (rem x C)
def word (C x : PTm n) := quo x C
def pack (C r z : PTm n) := z*C+pred r

ipra_subst index [rem]
ipra_subst word [quo]
ipra_subst pack

theorem index_congr (hc : Γ ⊢[PRAAx] C ≐ C') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] index C x ≐ index C' x' :=
  congrSucc (congrAp2 remF hx hc)

theorem word_congr (hc : Γ ⊢[PRAAx] C ≐ C') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] word C x ≐ word C' x' :=
  congrAp2 quoF hx hc

theorem pack_congr (hc : Γ ⊢[PRAAx] C ≐ C') (hr : Γ ⊢[PRAAx] r ≐ r')
    (hz : Γ ⊢[PRAAx] z ≐ z') : Γ ⊢[PRAAx] pack C r z ≐ pack C' r' z' :=
  congrAdd (congrMul hz hc) (congrPred hr)

theorem index_bounds (x : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (index C x) ⋏ le (index C x) C :=
  .andI (Common.one_le_succ _) (snd_lt (Common.pos_of_one_le hC) x)

theorem word_lt (hC : Γ ⊢[PRAAx] le one C) (hx : Γ ⊢[PRAAx] lt x (C*N)) :
    Γ ⊢[PRAAx] lt (word C x) N :=
  fst_lt (Common.pos_of_one_le hC) (lt_congr (.eqRefl _) (mul_comm C N) hx)

theorem pack_lt_right (hr : Γ ⊢[PRAAx] le one r) (cap : Γ ⊢[PRAAx] le r C)
    (hz : Γ ⊢[PRAAx] lt z N) : Γ ⊢[PRAAx] lt (pack C r z) (N*C) :=
  pair_lt hz (le_congr (Common.pos_of_one_le hr) (.eqRefl _) cap)

theorem pack_lt (hr : Γ ⊢[PRAAx] le one r) (cap : Γ ⊢[PRAAx] le r C)
    (hz : Γ ⊢[PRAAx] lt z N) : Γ ⊢[PRAAx] lt (pack C r z) (C*N) :=
  lt_congr (.eqRefl _) (mul_comm N C) (pack_lt_right hr cap hz)

theorem index_pack (z : PTm n) (hr : Γ ⊢[PRAAx] le one r) (cap : Γ ⊢[PRAAx] le r C) :
    Γ ⊢[PRAAx] index C (pack C r z) ≐ r := by
  have h := Common.pos_of_one_le hr
  exact (congrSucc (pair_snd (i := z) (Common.pos_of_one_le (le_trans hr cap))
    (le_congr h (.eqRefl _) cap))).eqTrans h.eqSymm

theorem word_pack (z : PTm n) (hr : Γ ⊢[PRAAx] le one r) (cap : Γ ⊢[PRAAx] le r C) :
    Γ ⊢[PRAAx] word C (pack C r z) ≐ z :=
  pair_fst (Common.pos_of_one_le (le_trans hr cap))
    (le_congr (Common.pos_of_one_le hr) (.eqRefl _) cap)

theorem pack_index_word (x : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] pack C (index C x) (word C x) ≐ x :=
  (congrAdd (.eqRefl _) (pred_succ (rem x C))).eqTrans (pair_eta (Common.pos_of_one_le hC) x).eqSymm

#print axioms index_congr
#print axioms word_congr
#print axioms pack_congr
#print axioms index_bounds
#print axioms word_lt
#print axioms pack_lt_right
#print axioms pack_lt
#print axioms index_pack
#print axioms word_pack
#print axioms pack_index_word

end LeanProofs.IPRA.Foundations.PositiveRadixPair
