import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Foundations.SignedUniformColumns

/-! # Realize a prescribed signed column sum

Put one scaled value at row zero of each column. Every positive
row count gives the same sum. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Foundations.SignedColumnEntry

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedUniformColumns (repeatBody repeat_at)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainFold (weighted)
open TerminalGainCopies (copies constant_at)
open TerminalEmbeddingSource (fees fees_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (a : PTm 2) : PTm 2 := eqb zero (var 0)*repeatBody a

def column (A : ZB) (P : PTm 1) : ZB :=
  let b := copies A P
  ⟨body b.pos,body b.neg⟩

theorem read (a : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body a*one) i (pairT p x) ≐ eqb zero i*inst2 a p x := by
  unfold body
  rw [inst2_mul,inst2_mul]
  have b : inst2 (eqb zero (var 0)) i (pairT p x) = eqb zero i := by
    simp only [inst2,subst_eqb,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero]
  have u : inst2 one i (pairT p x) = one := by simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
  rw [b,u]
  exact (Common.mul_one_right _).eqTrans (congrMul (.eqRefl _) (repeat_at a i p x))

theorem sum (a : PTm 2) (m p x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ap2 (sumF (body a*one)) m (pairT p x) ≐ inst2 a p x := by
  refine SingleIndexSums.single_sum _ _ zero _ _ hm ?_
  ipra_enter [_hi] using [subst_inst2,subst_pairT]
  exact read _ _ _ _

theorem total (A : ZB) (P m : PTm 1) (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt m x)) :
    Γ ⊢[PRAAx] ZT.eq ((fees (column A P) one m).val p x) (ZT.ofNat (scalarAt P x)*A.val p x) := by
  rw [fees_at]
  apply ZT.derive
  simp only [TerminalEmbeddingMean.total,column,weighted,ZB.toZ_sum]
  rw [natEq (sum _ _ p x hm),natEq (sum _ _ p x hm)]
  simp only [copies,weighted,inst2_mul,constant_at,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,Q.mk_mul,map_mul]
  ring

#print axioms sum
#print axioms total

end LeanProofs.IPRA.Foundations.SignedColumnEntry
