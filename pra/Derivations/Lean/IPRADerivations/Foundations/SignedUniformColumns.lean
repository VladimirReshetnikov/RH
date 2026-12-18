import IPRADerivations.Foundations.SignedWeightedColumns
import IPRADerivations.Foundations.SignedIncidence

/-! # A signed value repeated in each row of a column

The row argument is unused. The column index and parameter are
read from a pair. Multiply by a common natural weight before summing. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Foundations.SignedUniformColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingSource (fees fees_at)
open TerminalGainFold (weighted)
open TerminalGainCopies (copies constant_at)
open LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repeatBody (b : PTm 2) : PTm 2 := inst2 b (fstT (var 1)) (sndT (var 1))

def uniform (A : ZB) (P : PTm 1) : ZB :=
  let B := copies A P
  ⟨repeatBody B.pos, repeatBody B.neg⟩

theorem repeat_at (b : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatBody b) i (pairT p x) ≐ inst2 b p x := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT p x] (repeatBody b) ≐ inst2 b p x
  simp only [repeatBody,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_congr (inst2 b (var 0) (var 1) : PTm 2) with [fst_pair p x,snd_pair p x] using [subst_inst2]

theorem uniform_at (A : ZB) (P : PTm 1) (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((uniform A P).val i (pairT p x)) (ZT.ofNat (scalarAt P x)*A.val p x) := by
  apply ZT.derive
  rw [ZB.toZ_val, uniform, natEq (repeat_at _ _ _ _), natEq (repeat_at _ _ _ _)]
  simp only [copies,weighted,inst2_mul,constant_at,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,Q.mk_mul,map_mul]
  ring

theorem total (A : ZB) (m P : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (uniform A P) one m).val p x)
      (ZT.ofNat (scalarAt (m*P) x)*A.val p x) := by
  rw [fees_at]
  apply ZT.derive
  unfold TerminalEmbeddingMean.total
  refine (SignedIncidence.constant_sum (K := ZT.ofNat (scalarAt P x)*A.val p x) ?_).trans ?_
  · ipra_enter [_hi] using [ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,subst_scalarAt]
    apply ZT.derive
    rw [← ZT.toZ_eq (uniform_at A P (var 0) _ _)]
    simp [weighted,ZB.toZ_val,inst2,one]
  simp only [scalarAt,PTm.subst_mul,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms uniform_at
#print axioms total

end LeanProofs.IPRA.Foundations.SignedUniformColumns
