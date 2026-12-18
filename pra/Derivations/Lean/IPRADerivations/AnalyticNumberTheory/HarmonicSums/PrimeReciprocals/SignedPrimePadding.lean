import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMass
import IPRADerivations.Foundations.SignedCeilings

/-! # Increase the precision demand without changing signed charges

At each row add the same nonnegative term to the positive and negative
components. The signed column sums, including all their weighted
ceilings, are unchanged. The sum of the unsigned components of the
padded table now accounts for the supplied comparison table.
-/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimePadding

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_unique zceil_bounds)
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_one sum_const_of)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalEmbeddingMean (total)
open GRH.TerminalEmbeddingSource (fees fees_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (size size_fees_le)
open GRH.TerminalEmbeddingCost (exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (W : ZB) : PTm 2 :=
  inst2 (addBody W.pos W.neg) (fstT (var 1)) (sndT (var 1))

def padding (W : ZB) : ZB := ⟨mass W,mass W⟩

def reserve (V W : ZB) := V + padding W

theorem reserve_at (V W : ZB) (i x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((reserve V W).val i x) (V.val i x) := by
  apply ZT.derive
  change ZT.toZ Γ (ZB.mk (addBody V.pos (mass W)) (addBody V.neg (mass W)) |>.val i x) = _
  simp only [ZB.toZ_val,inst2_addBody,Q.mk_add,map_add]
  ring

theorem reserve_fees (V W : ZB) (w : PTm 2) (m : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (reserve V W) w m).val p x) ((fees V w m).val p x) := by
  rw [fees_at,fees_at]
  apply ZT.derive
  apply exchange
  ipra_enter [_hi] using [ZB.subst_val]
  exact reserve_at _ _ _ _

theorem reserve_sum (V W : ZB) (w b : PTm 2) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (fees (reserve V W) w m) b).sum N x)
      ((weighted (fees V w m) b).sum N x) := by
  apply ZT.derive
  apply exchange
  ipra_enter [_hi] using [ZB.subst_val]
  exact reserve_fees _ _ _ _ _ _

theorem zceil_congr {a b : ZT n} {d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hab : Γ ⊢[PRAAx] ZT.eq a b) :
    Γ ⊢[PRAAx] ZT.eq (zceil a d) (zceil b d) := by
  have h := zceil_bounds b d hd
  exact zceil_unique hd (by ipra_zle zsl h.andE₁ with -ZT.toZ_eq hab)
    (by ipra_zle zsl h.andE₂ with ZT.toZ_eq hab)

theorem reserve_ceil (V W : ZB) (w b : PTm 2) (m : PTm 1) (N x D : PTm n) {d : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] ZT.eq (zceil (ZT.ofNat D*(weighted (fees (reserve V W) w m) b).sum N x) d)
      (zceil (ZT.ofNat D*(weighted (fees V w m) b).sum N x) d) := by
  apply zceil_congr hd
  ipra_lc ZT.toZ Γ (ZT.ofNat D)*ZT.toZ_eq (reserve_sum V W w b m N x)

private theorem mass_sum (W : ZB) (m p x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mass W*one)) m (pairT p x) ≐
      m*(inst2 W.pos p x+inst2 W.neg p x) := by
  apply sum_const_of
  ipra_enter [_hi] using [subst_pairT,subst_inst2]
  simp only [inst2_mul,inst2_one]
  refine (Common.mul_one_right _).eqTrans ?_
  unfold mass
  rw [inst2,subst_inst2]
  simp only [subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]
  rw [inst2_addBody]
  exact .eqRefl _

theorem size_padding (W : ZB) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] size (fees (padding W) one m) N x ≐ two*scalarAt m x*size W N x := by
  unfold size weighted ZB.sum
  change _ ⊢[PRAAx] ap2 (sumF ((fees (padding W) one m).pos * GRH.TerminalGainWeight.mask)) N x +
    ap2 (sumF ((fees (padding W) one m).pos * GRH.TerminalGainWeight.mask)) N x ≐ _
  ipra_sum_lin on N [hi] using [subst_scalarAt]
  ipra_scope p sh Δ shifting [x]
  have e := mass_sum (Γ := Δ) W (scalarAt m x') p x'
  have r := fees_at (padding W) one m p x'
  dsimp only [ZB.val,total,weighted,ZB.sum,p,x',Syn.shift] at r
  dsimp only [p,x',Syn.shift] at e
  have ep := congrArg ZT.pos r
  dsimp only at ep
  rw [ep]
  dsimp only [padding]
  ipra_rw [e]
  ipra_ring

theorem size_reserve (V W : ZB) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] le (two*scalarAt m x*size W N x) (size (fees (reserve V W) one m) N x) :=
  le_congr (size_padding _ _ _ _) (.eqRefl _) (size_fees_le _ _ _ _ _ _)

#print axioms reserve_fees
#print axioms reserve_ceil
#print axioms size_padding
#print axioms size_reserve

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimePadding
