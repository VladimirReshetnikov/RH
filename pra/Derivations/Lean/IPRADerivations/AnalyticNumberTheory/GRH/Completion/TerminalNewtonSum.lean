import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingMean

/-! Sum signed slopes along a finite subdivision. Each segment
has its horizontal length as multiplicity. Clearing the slopes
by a factorial is exact for all the positive lengths at once.
Repeated endpoints pad the list to the common degree. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_quotient)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingMean (total)
open TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (B : PTm 2) := monus (shiftBody B) B

def path (B : PTm 2) (m y : PTm n) :=
  inst2 B zero y ≐ zero ⋏ inst2 B m y ≐ m ⋏
    .all (lt (var 0) (Syn.shift m) ⟶
      le (inst2 B (var 0) (Syn.shift y)) (inst2 B (succ (var 0)) (Syn.shift y)) ⋏
      le (inst2 B (succ (var 0)) (Syn.shift y)) (Syn.shift m))

def shifted (H : ZB) : ZB := ⟨shiftBody H.pos,shiftBody H.neg⟩
def drop (H : ZB) := H + -shifted H
def slope (B : PTm 2) (H : ZB) (L : PTm 1) :=
  weighted (drop H) (quo (fact (scalarAt L (var 1))) (width B))

theorem width_at (B : PTm 2) (i y : PTm n) :
    inst2 (width B) i y = monus (inst2 B (succ i) y) (inst2 B i y) := by
  change Syn.subst ![i,y] (monus (shiftBody B) B) = _
  rw [PTm.subst_monus]
  exact congrArg (monus · (inst2 B i y)) (inst2_shiftBody B i y)

theorem count (B : PTm 2) (m y : PTm n) (h : Γ ⊢[PRAAx] path B m y) :
    Γ ⊢[PRAAx] ap2 (sumF (width B)) m y ≐ m := by
  unfold path at h
  ipra_rcases h as ⟨start,finish,rows⟩
  have sub : Γ ⊢[PRAAx] ap2 (sumF (shiftBody B)) m y ≐ ap2 (sumF (addBody B (width B))) m y := by
    ipra_sum_congr [hi]
    rw [inst2_shiftBody,inst2_addBody,width_at]
    exact eq_add_of_le (rows.allOpen.wk.impE hi).andE₁
  ipra_lc natEq (sum_shift_balance (Γ := Γ) B m y) - natEq sub -
    natEq (sum_add (Γ := Γ) B (width B) m y) - natEq start + natEq finish

theorem drop_at (H : ZB) (i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((drop H).val i y) (H.val i y-H.val (succ i) y) := by
  apply ZT.derive
  change ZT.toZ Γ ⟨inst2 (addBody H.pos (shiftBody H.neg)) i y,
    inst2 (addBody H.neg (shiftBody H.pos)) i y⟩ = _
  rw [ZT.toZ_sub]
  simp only [ZT.toZ,ZB.val,inst2_addBody,inst2_shiftBody,Q.mk_add,map_add]
  ring

theorem telescope (H : ZB) (m y : PTm n) :
    ZT.toZ Γ ((drop H).sum m y) = ZT.toZ Γ (H.val zero y-H.val m y) := by
  have u := natEq (sum_shift_balance (Γ := Γ) H.pos m y)
  have v := natEq (sum_shift_balance (Γ := Γ) H.neg m y)
  simp only [drop,ZB.toZ_sum_add,ZB.toZ_sum_neg,ZT.toZ_sub]
  simp only [shifted,ZB.toZ_sum,ZB.toZ_val,Q.mk_add,map_add] at u v ⊢
  linear_combination -u+v

private theorem paid (d L : PTm n) (u : ZT n) (hd : Γ ⊢[PRAAx] le d L)
    (same : Γ ⊢[PRAAx] d ≐ zero ⟶ ZT.eq u (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat d*(ZT.ofNat (quo (fact L) d)*u)) (ZT.ofNat (fact L)*u) := by
  ipra_cases (zero_or_succ d) as [hz,hs] with [hd,same]
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_eq (same.impE hz),ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  · have factor := (factorial_quotient _ _ (Common.one_le_of_pos hs) hd).eqSymm
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq factor,Q.mk_mul,map_mul]
    ring

theorem weighted_slope (B : PTm 2) (H : ZB) (L : PTm 1) (i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (slope B H L) (width B)).val i y)
      (ZT.ofNat (inst2 (width B) i y)*(ZT.ofNat (quo (fact (scalarAt L y)) (inst2 (width B) i y))*
        (H.val i y-H.val (succ i) y))) := by
  have read : inst2 (quo (fact (scalarAt L (var 1))) (width B)) i y =
      quo (fact (scalarAt L y)) (inst2 (width B) i y) := by
    simp only [inst2,quo,fact,subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,
      Matrix.cons_val_zero,PTm.subst_zero]
  apply ZT.derive
  simp only [slope,weighted,ZT.toZ_mul,ZT.toZ_ofNat,← ZT.toZ_eq (drop_at (Γ := Γ) H i y)]
  simp only [ZB.toZ_val,inst2_mul,read,Q.mk_mul,map_mul]
  ring

theorem trace (B : PTm 2) (H : ZB) (L : PTm 1) (m y : PTm n)
    (hm : Γ ⊢[PRAAx] le m (scalarAt L y))
    (h : Γ ⊢[PRAAx] path B m y)
    (constant : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 B (var 0) (Syn.shift y) ≐ inst2 B (succ (var 0)) (Syn.shift y) ⟶
      ZT.eq (H.val (var 0) (Syn.shift y)) (H.val (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ZT.eq (total (slope B H L) (width B) m y)
      (ZT.ofNat (fact (scalarAt L y))*(H.val zero y-H.val m y)) := by
  apply ZT.derive
  rw [ZT.toZ_mul,← telescope]
  refine sum_scale _ (drop H) m y y _ ?_
  ipra_enter [hi] with [hm] using [subst_scalarAt,fact,subst_ap2]
  ipra_scope i sh Δ shifting [y]
  have rows := h.andE₂.andE₂.allOpen.wk.impE hi
  let d := inst2 (width B) i y'
  have delta : Δ ⊢[PRAAx] inst2 B (succ i) y' ≐ inst2 B i y'+d := by
    unfold d
    rw [width_at]
    exact eq_add_of_le rows.andE₁
  have hd := le_trans (le_congr (.eqRefl _) delta.eqSymm (le_add_left d _))
    (le_trans rows.andE₂ hm)
  have same : Δ ⊢[PRAAx] d ≐ zero ⟶ ZT.eq (H.val i y'-H.val (succ i) y') (ZT.ofNat zero) := by
    ipra_enter [hz] with [delta]
    have eq := delta.eqTrans ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _))
    have matchRows := (constant.allOpen.wk.wk.impE hi.wk).impE eq.eqSymm
    apply ZT.derive
    rw [ZT.toZ_sub,ZT.toZ_eq matchRows,sub_self,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  apply ZT.derive
  refine (ZT.toZ_eq (weighted_slope (Γ := Δ) B H L i y')).trans ?_
  refine (ZT.toZ_eq (paid d (scalarAt L y') _ hd same)).trans ?_
  rw [ZT.toZ_mul,ZT.toZ_mul]
  exact congrArg (_ * ·) (ZT.toZ_eq (drop_at H i y')).symm

#print axioms count
#print axioms trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonSum
