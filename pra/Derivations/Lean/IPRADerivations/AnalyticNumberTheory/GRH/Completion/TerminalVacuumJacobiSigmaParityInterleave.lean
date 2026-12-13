import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCell
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFlatMatrixSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-! Interleave two rational Gaussian arrays by a low bit, with exact finite sum and no canonical-entry assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 124000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInterleave

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalFiniteSum (sum sum_succ sum_zero sum_congr_bounded termsEqual addBody inst2_addBody)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks blockTotal)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiSigmaParityInverse (bit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tag (i k : PTm n) := two*i+k
def select (i a b : PTm n) := monus one i*a+i*b
ipra_subst tag
ipra_subst select

def interleave (f g : PTm 2) : PTm 2 :=
  select (rem (var 0) two) (inst2 f (quo (var 0) two) (var 1))
    (inst2 g (quo (var 0) two) (var 1))

theorem bit_bound (b : Bool) : Γ ⊢[PRAAx] lt (bit b : PTm n) two := by
  cases b <;> simp only [bit,Bool.false_eq_true,if_false,if_true] <;> ipra_le!

theorem inst_congr (f : PTm 2) {i j x y : PTm n} (e : Γ ⊢[PRAAx] i ≐ j)
    (a : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 f j y :=
  (toPR_eq f ![i,x]).eqSymm.eqTrans
    ((congrAp2 (PTm.toPR f) e a).eqTrans (toPR_eq f ![j,y]))

theorem read (f g : PTm 2) (b : Bool) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (interleave f g) (tag i (bit b)) x ≐ inst2 (if b then g else f) i x := by
  have a := div_mod_unique_at (Common.pos_of_one_le (Γ := Γ) Common.one_le_two)
    (.eqRefl (two*i+bit b)) (bit_bound b)
  change Γ ⊢[PRAAx] Syn.subst ![tag i (bit b),x] (interleave f g) ≐ _
  simp only [interleave,subst_select,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,two,PTm.subst_succ,PTm.subst_zero,subst_inst2]
  have hf := inst_congr f a.andE₁ (.eqRefl x)
  have hg := inst_congr g a.andE₁ (.eqRefl x)
  change Γ ⊢[PRAAx] select (rem (two*i+bit b) two)
    (inst2 f (quo (two*i+bit b) two) x) (inst2 g (quo (two*i+bit b) two) x) ≐ _
  refine (congrAdd (congrMul (congrMonus (.eqRefl one) a.andE₂) hf)
    (congrMul a.andE₂ hg)).eqTrans ?_
  cases b <;> simp only [bit,Bool.false_eq_true,if_false,if_true]
  · exact (congrAdd (congrMul (monus_zero one) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)
  · exact (congrAdd (congrMul (monus_self one) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)

private theorem remove_zero (a b : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd qzero a) b ≐ qadd a b := by ipra_gauss_eq

theorem row (f g : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody (interleave f g)) i (pairT two x) ≐
      qadd (inst2 f i x) (inst2 g i x) := by
  let t := interleave f g
  let y := pairT (two*i) x
  have a := (offset_at (Γ := Γ) t (two*i) zero x).eqTrans (read f g false i x)
  have b := (offset_at (Γ := Γ) t (two*i) one x).eqTrans (read f g true i x)
  exact (block_body_at t two i x).eqTrans ((GaussianRationalFiniteSum.sum_succ _ one y).eqTrans
    ((qadd_congr ((GaussianRationalFiniteSum.sum_succ _ zero y).eqTrans (qadd_congr (GaussianRationalFiniteSum.sum_zero _ y) a)) b).eqTrans
      (remove_zero _ _)))

theorem fold (f g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (interleave f g) (two*N) x ≐ sum (GaussianRationalFiniteSum.addBody f g) N x := by
  refine (sum_blocks _ _ _ _).eqTrans ?_
  unfold blockTotal
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [subst_pairT,one,two]
  exact row _ _ _ _

#print axioms bit_bound
#print axioms inst_congr
#print axioms read
#print axioms row
#print axioms fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityInterleave
