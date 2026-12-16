import IPRADerivations.Combinatorics.WeightedTests.SpreadImageLabels
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Image of a map on two tables and a finite index

Pack lengths A, B and C in that order. Only B and C are needed to
read a triple back. The two tables can have different alphabets. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Listing

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (code code_lt pair_lt pair_fst pair_snd rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C G i j k s q r : PTm n} {L : PTm 2}

def box (B C w : PTm n) := pairT B (pairT C w)

def image (L : PTm 2) : PTm 2 :=
  let b := fstT (var 1)
  let c := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let a := quo (var 0) c
  inst2 L (quo a b) (pairT (rem a b) (pairT (rem (var 0) c) w))

ipra_subst box

theorem image_at (L : PTm 2) (i w : PTm n) (hj : Γ ⊢[PRAAx] lt j B) (hk : Γ ⊢[PRAAx] lt k C) :
    Γ ⊢[PRAAx] inst2 (image L) ((i*B+j)*C+k) (box B C w) ≐ inst2 L i (pairT j (pairT k w)) := by
  have hb := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj)
  have hc := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hk)
  have e : Γ ⊢[PRAAx] inst2 (image L) ((i*B+j)*C+k) (box B C w) ≐
      inst2 L (quo (quo ((i*B+j)*C+k) C) B)
        (pairT (rem (quo ((i*B+j)*C+k) C) B) (pairT (rem ((i*B+j)*C+k) C) w)) := by
    change Γ ⊢[PRAAx] Syn.subst ![(i*B+j)*C+k,box B C w] (image L) ≐ _
    simp only [image,subst_inst2,subst_pairT,quo,rem,subst_ap2,subst_sndT,subst_fstT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,box]
    ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2]
  refine e.eqTrans ?_
  ipra_rw [pair_fst (i := i*B+j) hc hk,pair_snd (i := i*B+j) hc hk,
    pair_fst (i := i) hb hj,pair_snd (i := i) hb hj] using [subst_inst2]

theorem hit_of_triple {w : PTm n}
    (hi : Γ ⊢[PRAAx] lt i A) (hj : Γ ⊢[PRAAx] lt j B) (hk : Γ ⊢[PRAAx] lt k C)
    (hs : Γ ⊢[PRAAx] lt s G)
    (h : Γ ⊢[PRAAx] inst2 L i (pairT j (pairT k w)) ≐ s) :
    Γ ⊢[PRAAx] hit (image L) s (data (A*B*C) G (box B C w)) ≐ one := by
  have hg := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hs)
  apply hit_of_eq (pair_lt (pair_lt hi hj) hk)
  exact (load_at _ _ _ _ _).eqTrans ((congrAp2 remF ((image_at _ _ _ hj hk).eqTrans h)
    (.eqRefl _)).eqTrans (rem_of_lt hg hs))

theorem hit_of_tables (a b : PTm 2) (f u v w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hk : Γ ⊢[PRAAx] lt k C) (hs : Γ ⊢[PRAAx] lt s G)
    (h : Γ ⊢[PRAAx] inst2 L (code a f q u) (pairT (code b f r v) (pairT k w)) ≐ s) :
    Γ ⊢[PRAAx] hit (image L) s (data (pw (q*r) f*C) G (box (pw r f) C w)) ≐ one := by
  ipra_rw [pw_mul_bases] using [subst_hit,subst_data]
  exact hit_of_triple (code_lt a (Common.pos_of_one_le hq) f u)
    (code_lt b (Common.pos_of_one_le hr) f v) hk hs h

#print axioms image_at
#print axioms hit_of_triple
#print axioms hit_of_tables

end LeanProofs.IPRA.Combinatorics.WeightedTests.Listing
