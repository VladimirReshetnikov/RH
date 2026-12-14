import IPRADerivations.Algebra.FiniteSeries.WordIndex
import IPRADerivations.Algebra.FiniteSeries.Support

/-! # The valid multivariate positions form an additive support below the cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (substitutedExponent totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the exponent from the remainder and the degree from the quotient.
Reject an index if its digits do not reproduce both numbers. -/
def wordTest (d U i : PTm n) :=
  let B := wordBlock d U
  let e := rem i B
  let k := quo i B
  let A := decode (succ d) e U
  monus one (eqb (pairT (substitutedExponent A (succ d) U) (totalDegree A U)) (pairT e k))
ipra_subst wordTest [subst_eqb,substitutedExponent,totalDegree,subst_decode,subst_wordBlock,quo,rem]

def wordMask : PTm 2 := wordTest (fstT (var 1)) (sndT (var 1)) (var 0)

theorem word_mask_at (d U i : PTm n) :
    Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ wordTest d U i := by
  ipra_eval [wordMask,subst_wordTest]

theorem word_of_mask (d U i : PTm n)
    (h : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero) :
    let B := wordBlock d U
    Γ ⊢[PRAAx] word d U (rem i B) (quo i B) := by
  have eq := Common.eq_of_eqb_compl_zero ((word_mask_at _ _ _).eqSymm.eqTrans h)
  exact .andI ((fst_pair _ _).eqSymm.eqTrans eq.fstE) ((snd_pair _ _).eqSymm.eqTrans eq.sndE)

theorem word_mask_of_index (d U e k : PTm n)
    (w : Γ ⊢[PRAAx] word d U e k) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] inst2 wordMask (wordIndex d U e k) (pairT d U) ≐ zero := by
  have r := word_index_read _ _ _ _ w hk
  refine (word_mask_at _ _ _).eqTrans (Common.eqb_compl_zero_of_eq ?_)
  ipra_rw [r.andE₁,r.andE₂] using [substitutedExponent,totalDegree,subst_decode]
  exact congrPairT w.andE₁ w.andE₂

theorem word_mask_zero (d U : PTm n) :
    Γ ⊢[PRAAx] inst2 wordMask zero (pairT d U) ≐ zero :=
  (congrInst2 wordMask (word_index_zero d U).eqSymm (.eqRefl _)).eqTrans
    (word_mask_of_index _ _ _ _ (word_zero _ _) (zero_le _))

theorem word_mask_add (d U i j : PTm n)
    (hi : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero)
    (hj : Γ ⊢[PRAAx] inst2 wordMask j (pairT d U) ≐ zero)
    (h : Γ ⊢[PRAAx] lt (i+j) (wordLength d U)) :
    Γ ⊢[PRAAx] inst2 wordMask (i+j) (pairT d U) ≐ zero := by
  let B := wordBlock d U
  have split (z : PTm n) : Γ ⊢[PRAAx] z ≐ wordIndex d U (rem z B) (quo z B) :=
    (div_mod_at (word_block_pos _ _)).andE₁
  have addr := (congrAdd (split i) (split j)).eqTrans (word_index_add _ _ _ _ _ _)
  have room := word_index_room _ _ _ _ (lt_congr addr (.eqRefl _) h)
  have both := word_add _ _ _ _ _ _ (word_of_mask _ _ _ hi) (word_of_mask _ _ _ hj) room
  exact (congrInst2 wordMask addr (.eqRefl _)).eqTrans (word_mask_of_index _ _ _ _ both room)

theorem word_support_closed (d U : PTm n) :
    Γ ⊢[PRAAx] supportClosed wordMask (pairT d U) (wordLength d U) := by
  unfold supportClosed supportDiagonal
  ipra_enter [hm] using [subst_wordLength]
  ipra_enter [hi,left,right] with [hm] using [subst_wordLength,subst_inst2]
  have eq := eq_add_of_le (Common.le_of_lt_succ hi)
  exact (congrInst2 wordMask eq (.eqRefl _)).eqTrans
    (word_mask_add _ _ _ _ left right (lt_congr eq (.eqRefl _) hm))

#print axioms word_mask_at
#print axioms word_of_mask
#print axioms word_mask_of_index
#print axioms word_mask_zero
#print axioms word_mask_add
#print axioms word_support_closed

end LeanProofs.IPRA.Algebra.FiniteSeries
