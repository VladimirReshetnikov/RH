import IPRADerivations.Foundations.IntervalBranch
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchWidths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramIncrement

/-! # How many columns keep their height

The first selected height is k. At every subsequent step a carry
in the quotient counts the new columns. A whole reduced half-gap
fits at each selected height, even at the top of the diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_zero_of_le lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open TerminalGainArchLiftDiagrams (size initialColumns laterColumns)
open TerminalGainArchRowReserve (finalRank)
open Totient (quo_succ_readback)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k r j i : PTm n}

def kept (k r h : PTm n) :=
  below h k zero (eqb (rem (monus h k) (num 5*r+one)) zero * reducedHalfGap r)

ipra_subst kept [subst_reducedHalfGap,subst_eqb,rem]

theorem kept_below {h : PTm n} (r : PTm n) (low : Γ ⊢[PRAAx] lt h k) :
    Γ ⊢[PRAAx] kept k r h ≐ zero := of_lt _ _ low

theorem kept_rank (k r : PTm n) :
    Γ ⊢[PRAAx] kept k r k ≐ reducedHalfGap r := by
  refine (of_le _ _ (le_refl k)).eqTrans ?_
  ipra_rw [monus_self,rem_zero,eqb_of_eq (Prf.eqRefl zero),one_mul]

private theorem short_row (a w : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] size k r a w j i ≐ eqb i zero*a + initialColumns k r w + j*laterColumns r := by
  unfold size
  have z : Γ ⊢[PRAAx] monus i k ≐ zero := le_of_lt hi
  ipra_rw [z,(lt_bit_one_iff _ _).iffMpr hi,one_mul,quo_zero,monus_zero]

private theorem tall_row (r a w j : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hi : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] size k r a w j i ≐ monus j (quo (monus i k) (num 5*r+one))*laterColumns r := by
  unfold size
  ipra_rw* [eqb_zero_of_gt (le_trans hk hi),lt_bit_zero_of_le hi,zero_mul,zero_add]

private theorem carry (high : Γ ⊢[PRAAx] le k i) (row : Γ ⊢[PRAAx] lt i (finalRank k j r)) :
    let d := num 5*r+one
    let h := monus (succ i) k
    Γ ⊢[PRAAx] monus j (quo h d) + eqb (rem h d) zero ≐ monus j (quo (monus i k) d) := by
  intro d h
  let a := quo (monus i k) d
  let b := quo h d
  have lo : Γ ⊢[PRAAx] lt a j := Division.quo_lt_of_lt_mul (succ_eq_add_one _).eqSymm
    (lt_congr (.eqRefl _) (mul_comm _ _) (Order.monus_lt_of_le_of_lt_add high row))
  have qr : Γ ⊢[PRAAx] b ≐ a + eqb (rem h d) zero := by
    dsimp only [b,h,a]
    ipra_rw [Common.monus_succ_of_le high]
    exact quo_succ_readback _ _
  have hi : Γ ⊢[PRAAx] le b j := by ipra_le! with [qr,lo,Common.eqb_le_one (rem h d) zero]
  apply add_left_cancel (a := a)
  exact Prf.eqTrans (t := a + eqb (rem h d) zero + monus j b) (by ipra_ring)
    ((congrAdd qr.eqSymm (.eqRefl _)).eqTrans
      ((eq_add_of_le hi).eqSymm.eqTrans (eq_add_of_le (le_of_lt lo))))

theorem size_kept (a w : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (cap : Γ ⊢[PRAAx] le k (succ r))
    (row : Γ ⊢[PRAAx] lt i (finalRank k j r)) :
    Γ ⊢[PRAAx] le (size k r a w j (succ i) + kept k r (succ i)) (size k r a w j i) := by
  ipra_cases lt_or_le i k as [low,high] with [hk,hr,cap,row]
  · have prev := short_row (j := j) (r := r) a w low
    ipra_cases lt_or_le (succ i) k as [inner,edge] with [hk,hr,cap,low,prev]
    · ipra_rw [prev,short_row a w inner,kept_below r inner,eqb_zero_of_gt (Common.one_le_succ i)]
      ipra_le!
    · have eq := le_antisymm low edge
      ipra_rw [prev,eq,kept_rank,tall_row r a w j hk (le_refl k),
        monus_self,quo_zero,monus_zero] using [subst_kept,
          TerminalGainArchLiftDiagrams.subst_size]
      ipra_le! with [initial_width k r w hr cap]
  · have hi := le_trans high (le_succ_self i)
    have step := carry high row
    let h := monus (succ i) k
    let d := num 5*r+one
    have stay : _ ⊢[PRAAx] kept k r (succ i) ≐ eqb (rem h d) zero * reducedHalfGap r := of_le _ _ hi
    ipra_rw [tall_row r a w j hk hi,tall_row r a w j hk high,stay,step.eqSymm,add_mul]
    exact add_le_add_left _ (mul_le_mul_left _ (later_width _ hr))

#print axioms subst_kept
#print axioms kept_below
#print axioms kept_rank
#print axioms size_kept

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
