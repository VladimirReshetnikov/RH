import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorColumns
import IPRADerivations.Core.OrderTactics

/-! A translate occupies a consecutive block of columns. Sum its
signed trace estimates before taking the absolute value and dividing
by the common denominator of the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open SpreadGramEntries (Coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def segment (a : ZB) : ZB := ⟨offB a.pos,offB a.neg⟩
def blocks (a : ZB) : ZB := ⟨blkB a.pos,blkB a.neg⟩

def window (P : Projector) (X : Coordinates) (L N g d x : PTm n) :=
  (segment (columns P X)).sum d (pairT (g*d) (inputs L N x))

theorem segment_at (a : ZB) (g d j y : PTm n) :
    ZT.toZ Γ ((segment a).val j (pairT (g*d) y)) = ZT.toZ Γ (a.val (g*d+j) y) := by
  rw [ZB.toZ_val,ZB.toZ_val]
  unfold segment
  rw [natEq (inst2_offB_pair _ _ _ _),natEq (inst2_offB_pair _ _ _ _)]

theorem block_at (a : ZB) (g d y : PTm n) :
    ZT.toZ Γ ((blocks a).val g (pairT d y)) = ZT.toZ Γ ((segment a).sum d (pairT (g*d) y)) := by
  rw [ZB.toZ_val,ZB.toZ_sum]
  unfold blocks segment
  rw [natEq (blk_at _ _ _ _),natEq (blk_at _ _ _ _)]

theorem regroup (P : Projector) (X : Coordinates) (L G d x : PTm n) :
    ZT.toZ Γ (realFrobenius P X L (G*d) x) =
      ZT.toZ Γ ((blocks (columns P X)).sum G (pairT d (inputs L (G*d) x))) := by
  rw [by_column,ZB.toZ_sum,ZB.toZ_sum]
  unfold blocks
  rw [natEq (block_sum _ _ _ _),natEq (block_sum _ _ _ _)]

def near (P : Projector) (X : Coordinates) (q : PTm 2) (L G d A H D x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    zle (ZT.ofNat (Syn.shift D*(Syn.shift A*Syn.shift H*inst2 q (var 0) (Syn.shift x))))
      (window P X (Syn.shift L) (Syn.shift (G*d)) (var 0) (Syn.shift d) (Syn.shift x) +
        ZT.ofNat (Syn.shift D*(Syn.shift d*Syn.shift H))))

private theorem signed_row {u v w : PTm n} {a b : ZT n}
    (eq : Γ ⊢[PRAAx] u ≐ v) (same : ZT.toZ Γ a = ZT.toZ Γ b)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat u) (a+ZT.ofNat w)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat v) (b+ZT.ofNat w) := by
  have e := zle_toZ h
  rw [ZT.toZ_add,same,ZT.toZ_ofNat,natEq eq,← ZT.toZ_ofNat v] at e
  exact zle_of_toZ _ (e.trans (ZT.toZ_add _ _).symm)

theorem aggregate (a : ZB) (q : PTm 2) (G x y C E : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      zle (ZT.ofNat (Syn.shift C*inst2 q (var 0) (Syn.shift x)))
        (a.val (var 0) (Syn.shift y)+ZT.ofNat (Syn.shift E)))) :
    Γ ⊢[PRAAx] le (C*ap2 (sumF q) G x) (zabs (a.sum G y)+G*E) := by
  have signed : Γ ⊢[PRAAx] le (C*ap2 (sumF q) G x+ap2 (sumF a.neg) G y)
      (ap2 (sumF a.pos) G y+G*E) := by
    ipra_sum_lin on G [hg]
    have cell := h.allOpen.wk.impE hg
    exact le_congr (congrAdd (.eqRefl _) (add_zero _)) (add_zero _) cell
  have split := Common.le_add_monus (Γ := Γ) (ap2 (sumF a.pos) G y) (ap2 (sumF a.neg) G y)
  apply le_of_add_le_add_right (c := ap2 (sumF a.neg) G y)
  ipra_le! with [signed,split] using [zabs,ad,ZB.sum]

theorem lower (P : Projector) (X : Coordinates) (q : PTm 2) (L G d A H D x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] near P X q L G d A H D x) :
    Γ ⊢[PRAAx] le (A*H*ap2 (sumF q) G x) (amount P X L (G*d) x D+G*d*H) := by
  have raw : Γ ⊢[PRAAx] le (D*(A*H)*ap2 (sumF q) G x)
      (zabs (realFrobenius P X L (G*d) x)+G*(D*(d*H))) := by
    refine le_congr (.eqRefl _) (congrAdd (zabs_congr (regroup P X L G d x)).eqSymm (.eqRefl _))
      (aggregate _ _ _ _ _ _ _ ?_)
    ipra_enter [hg] using [subst_inputs]
    have row := h.allOpen.wk.impE hg
    simp only [Syn.shift,PTm.subst_mul] at row
    exact signed_row (mul_assoc _ _ _).eqSymm (block_at _ _ _ _).symm row
  have pos := Common.pos_of_one_le hd
  exact le_congr (.eqRefl _) (Division.div_mod_add_mul pos).andE₁
    (Division.le_quo_of_mul_le pos (le_congr (by ipra_ring) (by ipra_ring) raw))

#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram
