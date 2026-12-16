import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.OrderTactics

/-! # Packing and decoding an index in a rectangular array of square blocks

The bounds imply positivity of the stride whenever an index exists.
No separate assumption on either dimension is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.TripleIndex

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd pair_eta fst_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B M i k m t : PTm n}

def pack (B i k m : PTm n) := (i*B+k)*B+m
def first (B t : PTm n) := quo (quo t B) B
def second (B t : PTm n) := rem (quo t B) B
def third (B t : PTm n) := rem t B

ipra_subst pack
ipra_subst first [quo]
ipra_subst second [quo,rem]
ipra_subst third [rem]

theorem pack_lt (hi : Γ ⊢[PRAAx] lt i M) (hk : Γ ⊢[PRAAx] lt k B)
    (hm : Γ ⊢[PRAAx] lt m B) : Γ ⊢[PRAAx] lt (pack B i k m) (M*B*B) :=
  pair_lt (pair_lt hi hk) hm

theorem first_pack (i : PTm n) (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    Γ ⊢[PRAAx] first B (pack B i k m) ≐ i := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hm)
  exact (congrAp2 quoF (pair_fst pos hm) (.eqRefl _)).eqTrans (pair_fst pos hk)

theorem second_pack (i : PTm n) (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    Γ ⊢[PRAAx] second B (pack B i k m) ≐ k := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hm)
  exact (congrAp2 remF (pair_fst pos hm) (.eqRefl _)).eqTrans (pair_snd pos hk)

theorem third_pack (i : PTm n) (hk : Γ ⊢[PRAAx] lt k B) (hm : Γ ⊢[PRAAx] lt m B) :
    Γ ⊢[PRAAx] third B (pack B i k m) ≐ m :=
  pair_snd (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hk)) hm

private theorem stride (ht : Γ ⊢[PRAAx] lt t (M*B*B)) :
    Γ ⊢[PRAAx] B ≐ succ (pred B) :=
  Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) ht))

theorem bounds (ht : Γ ⊢[PRAAx] lt t (M*B*B)) :
    Γ ⊢[PRAAx] lt (first B t) M ⋏ lt (second B t) B ⋏ lt (third B t) B := by
  have pos := stride ht
  exact .andI (fst_lt pos (fst_lt pos ht)) (.andI (div_mod_at pos).andE₂ (div_mod_at pos).andE₂)

theorem unpack (ht : Γ ⊢[PRAAx] lt t (M*B*B)) :
    Γ ⊢[PRAAx] pack B (first B t) (second B t) (third B t) ≐ t := by
  have pos := stride ht
  exact ((pair_eta pos t).eqTrans
    (congrAdd (congrMul (pair_eta pos (quo t B)) (.eqRefl _)) (.eqRefl _))).eqSymm

#print axioms pack_lt
#print axioms first_pack
#print axioms second_pack
#print axioms third_pack
#print axioms bounds
#print axioms unpack

end LeanProofs.IPRA.Foundations.TripleIndex
