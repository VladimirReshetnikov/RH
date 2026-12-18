import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowChild
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedDivisors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayoutStep
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularBasis

/-! # Prescribing a trace pairing by the lowest digit

If the trace functional takes the value one at the first unit vector,
each choice of the remaining digits admits exactly one first digit
for each prescribed residue. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadSingular (tracePair subst_tracePair unitVector subst_unitVector unit_digit unit_lt)
open TerminalRowChild (child_coef_zero child_coef_succ child_word_bound)
open ShiftedDivisors (modSub modSub_lt rem_add_modSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N s m a z v j : PTm n}

private theorem digit_index {i j : PTm n} (p v : PTm n) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] digit p v i ≐ digit p v j :=
  congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF e (.eqRefl _))) (.eqRefl _)

theorem low_step (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hv : Γ ⊢[PRAAx] lt v (pw p (pred m))) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] step p m (v*p+zero) (unitVector p m zero) j ≐ v*p+j := by
  have pos := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      digit (Syn.shift p) (Syn.shift (step p m (v*p+zero) (unitVector p m zero) j)) (var 0) ≐
        digit (Syn.shift p) (Syn.shift (v*p+j)) (var 0)) := by
    ipra_enter [hi] with [hp,pos,hj] using [subst_digit,subst_step,subst_unitVector]
    ipra_scope i sh Δ shifting [p,v,j]
    refine (read_step _ _ _ _ _ _ hp hi).eqTrans ?_
    ipra_rw [unit_digit _ _ _ _ hp hi]
    ipra_cases zero_or_succ i as [z,t] with [hp,pos,hj]
    · have e := (digit_index p' (v'*p'+zero) z).eqTrans (child_coef_zero v' pos pos)
      have a := ((congrMul (.eqRefl j') (eqb_of_eq z.eqSymm)).eqTrans (Common.mul_one_right _))
      have b := (digit_index p' (v'*p'+j') z).eqTrans (child_coef_zero v' pos hj)
      exact (congrAp2 remF ((congrAdd e a).eqTrans (zero_add _)) (.eqRefl _)).eqTrans
        ((Euler.rem_small hp hj).eqTrans b.eqSymm)
    have ne := Common.ne_of_lt (show _ ⊢[PRAAx] lt zero i from
      le_congr (.eqRefl _) t.eqSymm (Common.one_le_succ _))
    have e := (digit_index p' (v'*p'+zero) t).eqTrans (child_coef_succ v' _ pos pos)
    have a := (congrMul (.eqRefl j') (eqb_of_ne ne)).eqTrans (mul_zero _)
    have b := (digit_index p' (v'*p'+j') t).eqTrans (child_coef_succ v' _ pos hj)
    exact (congrAp2 remF ((congrAdd e a).eqTrans (add_zero _)) (.eqRefl _)).eqTrans
      ((Euler.rem_small hp (Euler.rem_lt hp _)).eqTrans b.eqSymm)
  have b := lt_congr (.eqRefl _) (congrAp2 powF (Common.pos_of_one_le hm).eqSymm (.eqRefl p))
    (child_word_bound pos hv hj)
  exact word_ext pos (step_lt _ _ _ _ _ hp) b (e.allOpen.wk.impE .hyp0)

variable (D : PTm 3)

def digitTrace (p N s a z v : PTm n) := tracePair p N s a (layout D p N s v z)

def phaseWord (p N s a z v j : PTm n) :=
  v*p + modSub p j (digitTrace D p N s a z (v*p+zero))

ipra_subst digitTrace [subst_tracePair,subst_layout]
ipra_subst phaseWord [subst_digitTrace,modSub]

theorem phase_word (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] digitTrace D p N s a z (unitVector p m zero) ≐ one)
    (hv : Γ ⊢[PRAAx] lt v (pw p (pred m))) (hj : Γ ⊢[PRAAx] lt j p) :
    let w := phaseWord D p N s a z v j
    Γ ⊢[PRAAx] lt w (pw p m) ⋏ quo w p ≐ v ⋏ digitTrace D p N s a z w ≐ j := by
  intro w
  have pos := le_trans Common.one_le_two hp
  have eq := Common.pos_of_two_le hp
  let t := digitTrace D p N s a z (v*p+zero)
  have h := modSub_lt eq j t
  have b {c : PTm n} (hc : Γ ⊢[PRAAx] lt c p) : Γ ⊢[PRAAx] lt (v*p+c) (pw p m) :=
    lt_congr (.eqRefl _) (congrAp2 powF (Common.pos_of_one_le hm).eqSymm (.eqRefl p))
      (child_word_bound pos hv hc)
  refine .andI (b h) (.andI (BlockSum.qr_block (i := v) eq h).andE₁ ?_)
  have read := layout_pair D p N s m a _ _ z (modSub p j t) hp (b pos) (unit_lt p m zero hp)
  unfold digitTrace at unit ⊢
  ipra_rw [low_step hp hm hv h,unit,Common.mul_one_right] at read using [subst_tracePair,subst_layout]
  exact read.eqTrans ((rem_add_modSub eq _ _).eqTrans (Euler.rem_small hp hj))

#print axioms low_step
#print axioms phase_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
