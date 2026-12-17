import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum
import IPRADerivations.Core.BlockSum

/-! # Apply one permutation independently in every block

A block index is the quotient by the common width. Reindex only the
remainder. A bound on the inner map suffices for composition even
when the two maps use different parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at
  inverseLaw subst_inverseLaw inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {N z : PTm n}

def copies (p : PTm 2) : PTm 2 :=
  let w := fstT (var 1)
  quo (var 0) w * w + inst2 p (rem (var 0) w) (sndT (var 1))

theorem copies_at (p : PTm 2) (i N z : PTm n) :
    Γ ⊢[PRAAx] inst2 (copies p) i (pairT N z) ≐ quo i N * N + inst2 p (rem i N) z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT N z] (copies p) ≐ _
  simp only [copies,PTm.subst_add,PTm.subst_mul,subst_ap2,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAdd (congrMul (congrAp2 quoF (.eqRefl i) (fst_pair _ _)) (fst_pair _ _))
    (congrInst2 p (congrAp2 remF (.eqRefl i) (fst_pair _ _)) (snd_pair _ _))

theorem copies_block (p : PTm 2) (a z : PTm n) {b : PTm n}
    (pos : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] inst2 (copies p) (a*N + b) (pairT N z) ≐ a*N + inst2 p b z := by
  have qr := BlockSum.qr_block (i := a) (Common.pos_of_one_le pos) hb
  exact (copies_at _ _ _ _).eqTrans (congrAdd (congrMul qr.andE₁ (.eqRefl _))
    (congrInst2 p qr.andE₂ (.eqRefl _)))

theorem copies_compose (q : PTm 2) (i w : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] inst2 (copies q) (inst2 (copies p) i (pairT N z)) (pairT N w) ≐
      quo i N * N + inst2 q (inst2 p (rem i N) z) w := by
  have hr := (div_mod_at (x := i) (Common.pos_of_one_le pos)).andE₂
  exact (congrInst2 _ (copies_at _ _ _ _) (.eqRefl _)).eqTrans
    (copies_block _ _ _ pos (range_at _ _ _ _ range hr))

theorem copies_range (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] boundedRange (copies p) (m*N) (pairT N z) := by
  unfold boundedRange
  ipra_enter [hi] with [pos,range] using [subst_boundedRange,subst_inst2]
  have hn := Common.pos_of_one_le pos
  have block := Division.quo_lt_of_lt_mul hn (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  refine lt_congr (copies_at _ _ _ _).eqSymm (.eqRefl _) (Order.mul_add_lt_mul block ?_)
  exact range_at _ _ _ _ range (div_mod_at hn).andE₂

theorem copies_inverse (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N z) (inv : Γ ⊢[PRAAx] inverseLaw p q N z) :
    Γ ⊢[PRAAx] inverseLaw (copies p) (copies q) (m*N) (pairT N z) := by
  unfold inverseLaw
  ipra_enter [_hi] with [pos,range,inv] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
  have parts := div_mod_at (x := var 0) (Common.pos_of_one_le pos)
  exact (copies_compose _ _ _ pos range).eqTrans
    ((congrAdd (mul_comm _ _) (inverse_at _ _ _ _ _ inv parts.andE₂)).eqTrans parts.andE₁.eqSymm)

theorem copies_permutes (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] permutes (copies p) (copies q) (m*N) (pairT N z) :=
  .andI (copies_range m pos h.andE₁)
    (.andI (copies_range m pos h.andE₂.andE₁)
      (.andI (copies_inverse m pos h.andE₁ h.andE₂.andE₂.andE₁)
        (copies_inverse m pos h.andE₂.andE₁ h.andE₂.andE₂.andE₂)))

#print axioms copies_at
#print axioms copies_compose
#print axioms copies_permutes

end LeanProofs.IPRA.Analysis.RationalPermutationSum
