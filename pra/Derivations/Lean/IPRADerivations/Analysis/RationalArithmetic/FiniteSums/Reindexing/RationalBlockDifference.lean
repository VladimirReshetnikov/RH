import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalBlockPermutation

/-! # Invariance of block indices and relative positions

The two coordinates may belong to different blocks. Reindex both by
the same map within their blocks. If their relative position is unchanged,
the original and reindexed pairs select the same table entry. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open GaussianRationalPermutationSum (boundedRange range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {N z w i j : PTm n}

theorem copies_coordinates (i : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (range : Γ ⊢[PRAAx] boundedRange p N z) :
    let x := inst2 (copies p) i (pairT N z)
    Γ ⊢[PRAAx] (quo x N ≐ quo i N) ⋏ (rem x N ≐ inst2 p (rem i N) z) := by
  have hn := Common.pos_of_one_le pos
  have hr := range_at p _ _ _ range (div_mod_at (x := i) hn).andE₂
  have qr := BlockSum.qr_block (i := quo i N) hn hr
  have e := copies_at (Γ := Γ) p i N z
  exact .andI ((congrAp2 quoF e (.eqRefl _)).eqTrans qr.andE₁)
    ((congrAp2 remF e (.eqRefl _)).eqTrans qr.andE₂)

def key (q : PTm 2) (N w i j : PTm n) :=
  pairT (quo i N) (pairT (quo j N) (inst2 q (rem j N) (pairT (rem i N) w)))

ipra_subst key [quo,rem,subst_inst2,subst_pairT]

theorem copies_key (pos : Γ ⊢[PRAAx] le one N) (range : Γ ⊢[PRAAx] boundedRange p N z)
    (diff : Γ ⊢[PRAAx] inst2 q (inst2 p (rem j N) z) (pairT (inst2 p (rem i N) z) w) ≐
      inst2 q (rem j N) (pairT (rem i N) w)) :
    Γ ⊢[PRAAx] key q N w (inst2 (copies p) i (pairT N z)) (inst2 (copies p) j (pairT N z)) ≐
      key q N w i j := by
  have a := copies_coordinates i pos range
  have b := copies_coordinates j pos range
  exact Common.congrPairT a.andE₁ (Common.congrPairT b.andE₁
    ((congrInst2 q b.andE₂ (Common.congrPairT a.andE₂ (.eqRefl w))).eqTrans diff))

#print axioms copies_coordinates
#print axioms copies_key

end LeanProofs.IPRA.Analysis.RationalPermutationSum
