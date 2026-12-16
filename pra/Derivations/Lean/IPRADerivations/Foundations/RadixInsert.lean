import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics

/-! # Overwriting one digit of a bounded radix word

Keep exactly n digits, replacing position j by the residue of a.
An index outside the word leaves every retained digit unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.Foundations.RadixInsert

open_ipra
open RuntimePermutationWords (digit subst_digit)
open ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem digit_zero (q i : PTm k) : Γ ⊢[PRAAx] digit q zero i ≐ zero :=
  (congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _)

private def update (q x j a i : PTm k) :=
  rem (eqb i j * a + monus one (eqb i j) * digit q x i) q

ipra_subst update

private def body : PTm 2 :=
  let qx := fstT (var 1)
  let ja := sndT (var 1)
  update (fstT qx) (sndT qx) (fstT ja) (sndT ja) (var 0)

def insert (q n x j a : PTm k) := packed body n (pairT (pairT q x) (pairT j a)) q

ipra_subst insert [subst_packed]

private theorem body_at (q x j a i : PTm k) :
    Γ ⊢[PRAAx] inst2 body i (pairT (pairT q x) (pairT j a)) ≐ update q x j a i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT q x) (pairT j a)] body ≐ _
  simp only [body,subst_update,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_update]

private theorem bounded (n x j a : PTm k) {q : PTm k} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift n) ⟶
      lt (inst2 body (var 0) (Syn.shift (pairT (pairT q x) (pairT j a)))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  exact lt_congr (body_at _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem insert_lt (n x j a : PTm k) {q : PTm k} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (insert q n x j a) (pw q n) :=
  packed_lt _ _ _ _ (bounded n x j a hq)

private theorem read (x j a : PTm k) {q n i : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] digit q (insert q n x j a) i ≐ update q x j a i :=
  (packed_digit _ _ _ _ _ (bounded n x j a hq) hi).eqTrans (body_at _ _ _ _ _)

theorem digit_insert (x : PTm k) {q n j a : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] digit q (insert q n x j a) j ≐ a := by
  refine (read x j a hq hj).eqTrans ?_
  unfold update
  ipra_rw [eqb_of_eq (Prf.eqRefl j),monus_self,zero_mul,add_zero,one_mul] using [subst_digit]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le hq) ha).andE₂

theorem digit_other (x j a : PTm k) {q n i : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i n) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] digit q (insert q n x j a) i ≐ digit q x i := by
  refine (read x j a hq hi).eqTrans ?_
  unfold update
  ipra_rw [eqb_of_ne hne,monus_zero,zero_mul,zero_add,one_mul] using [subst_digit]
  exact Division.rem_idempotent (Common.pos_of_one_le hq)

#print axioms digit_zero
#print axioms insert_lt
#print axioms digit_insert
#print axioms digit_other

end LeanProofs.IPRA.Foundations.RadixInsert
