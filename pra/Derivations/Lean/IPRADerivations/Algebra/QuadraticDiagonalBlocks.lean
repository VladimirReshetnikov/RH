import IPRADerivations.Algebra.QuadraticMatrixSlots
import IPRADerivations.Algebra.QuadraticProductCongruence
import IPRADerivations.Core.InductionSubstitution
import IPRADerivations.Foundations.SignedBlockSum

/-! # Products with a repeated diagonal block in a quadratic order

The single block D acts on each block row or column separately.
Only the slice of the other factor meeting D at that position
enters the product. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalArgs (R z : PTm n) := pairT R z

private def diagonalEntry (D : QBody) (R z s t : PTm n) :=
  scale (ZT.ofNat (eqb (quo s R) (quo t R))) (D.cell (rem s R) (rem t R) z)

def diagonal (D : QBody) := bundle (k := 2) (diagonalEntry D (var 2) (var 3) (var 1) (var 0))

theorem diagonal_at (D : QBody) (R z i h j l : PTm n)
    (hh : Γ ⊢[PRAAx] lt h R) (hl : Γ ⊢[PRAAx] lt l R) :
    Γ ⊢[PRAAx] QT.eqFm ((diagonal D).cell (i*R+h) (j*R+l) (diagonalArgs R z))
      (scale (ZT.ofNat (eqb i j)) (D.cell h l z)) := by
  have u := bundle_at (Γ := Γ) (k := 2) (diagonalEntry D (var 2) (var 3) (var 1) (var 0))
    (j*R+l) ![i*R+h,R,z]
  simp only [diagonalEntry,scale,cell,val,ZT.subst_mul,ZT.subst_ofNat,subst_eqb,
    quo,rem,subst_ap2,ZB.subst_val,subst_pairT] at u
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hh)
  have a := div_mod_unique_at pos (congrAdd (mul_comm i R) (.eqRefl h)) hh
  have b := div_mod_unique_at pos (congrAdd (mul_comm j R) (.eqRefl l)) hl
  have e := ZT.ofNat_congr (Common.congrEqb a.andE₁ b.andE₁)
  have v := D.cell_congr z a.andE₂ b.andE₂
  refine qt_trans (v := diagonalEntry D R z (i*R+h) (j*R+l)) u (.andI ?_ ?_) <;>
    simp only [diagonalEntry,scale]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq e,ZT.toZ_eq v.andE₁]
  · apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq e,ZT.toZ_eq v.andE₂]

theorem sum_block (f g : QBody) (L R u x y : PTm n) (hu : Γ ⊢[PRAAx] lt u L)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift R)) ⟶
        QT.eqFm (f.val (var 1*Syn.shift (Syn.shift R)+var 0) (Syn.shift (Syn.shift x)))
          (scale (ZT.ofNat (eqb (var 1) (Syn.shift (Syn.shift u)))) (g.val (var 0) (Syn.shift (Syn.shift y))))))) :
    Γ ⊢[PRAAx] QT.eqFm (f.sum (L*R) x) (g.sum R y) :=
  .andI (ZB.sum_block f.re g.re L R u x y hu (.allImpI (.allImpI h.allImpOpen.allImpOpen.andE₁)))
    (ZB.sum_block f.im g.im L R u x y hu (.allImpI (.allImpI h.allImpOpen.allImpOpen.andE₂)))

private theorem masked {s u : PTm n} {v w : QT n}
    (h : Γ ⊢[PRAAx] s ≐ u ⟶ QT.eqFm v w) :
    Γ ⊢[PRAAx] QT.eqFm (scale (ZT.ofNat (eqb s u)) v) (scale (ZT.ofNat (eqb s u)) w) := by
  ipra_rcases eq_or_ne s u as hit | miss with [h]
  · have e := h.impE hit
    refine .andI ?_ ?_
    · ipra_zlc [scale] ZT.toZ _ (ZT.ofNat (eqb s u)) * e.andE₁
    · ipra_zlc [scale] ZT.toZ _ (ZT.ofNat (eqb s u)) * e.andE₂
  · refine .andI ?_ ?_ <;> apply ZT.derive <;>
      simp [scale,ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_ne miss)]

private theorem select_term (a b : ZT n) (s u : PTm n) (d e x y w : QT n)
    (hd : Γ ⊢[PRAAx] QT.eqFm d (scale (ZT.ofNat (eqb s u)) e))
    (hx : Γ ⊢[PRAAx] s ≐ u ⟶ QT.eqFm x y)
    (hw : Γ ⊢[PRAAx] QT.eqFm w (QT.mul a b e y)) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b d x) (scale (ZT.ofNat (eqb s u)) w) := by
  refine qt_trans (v := scale (ZT.ofNat (eqb s u)) (QT.mul a b e x)) (.andI ?_ ?_) (masked ?_)
  · apply ZT.derive
    simp only [QT.mul,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq hd.andE₁,ZT.toZ_eq hd.andE₂]
    ring
  · apply ZT.derive
    simp only [QT.mul,scale,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq hd.andE₁,ZT.toZ_eq hd.andE₂]
    ring
  · refine .impI (qt_trans ?_ (qt_symm hw.wk))
    apply QT.derive a b
    rw [QT.toQ_mul,QT.toQ_mul,QT.toQ_eq _ _ (hx.wk.impE Prf.hyp0)]

theorem product_diagonal_left (D X W : QBody) (a b : ZT n) (L R i h j j' z x w : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hh : Γ ⊢[PRAAx] lt h R)
    (hyp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      QT.eqFm (X.cell (Syn.shift i*Syn.shift R+var 0) (Syn.shift j) (Syn.shift x))
        (W.cell (var 0) (Syn.shift j') (Syn.shift w)))) :
    Γ ⊢[PRAAx] QT.eqFm (product (diagonal D) X a b (L*R) (i*R+h) j (diagonalArgs R z) x)
      (product D W a b R h j' z w) := by
  refine sum_block _ _ L R i _ _ hi ?_
  ipra_enter [_hs] with [hh,hyp] using [QT.eqFm,cell,val,ZT.subst_eq,ZB.subst_val]
  simp only [InductTactics.subst_up_shift_raw] at hyp
  refine .allImpI ?_
  simp only [termArgs,diagonalArgs,subst_args,subst_pairT,PTm.subst_mul,PTm.subst_add]
  ipra_scope [s,k] sh Δ shifting [R,i,h,z,x,w]
  let c := liftZ (liftZ a)
  let d := liftZ (liftZ b)
  have p := diagonal_at (Γ := Δ) D R' z' i' h' s k (Order.shift_lt hh).wk Prf.hyp0
  refine qt_trans (terms_at (diagonal D) X c d (i'*R'+h') (sh j) _ x' (s*R'+k))
    (select_term c d s i' _ _ _ _ _ ?_ ?_ (terms_at D W c d h' (sh j') z' w' k))
  · refine qt_trans p (.andI ?_ ?_) <;> apply ZT.derive <;>
      simp only [scale,ZT.toZ_mul] <;>
      exact congrArg (· * _) (ZT.toZ_eq (ZT.ofNat_congr (eqb_comm (Γ := Δ) i' s)))
  · refine .impI (qt_trans (X.cell_congr x' (congrAdd (congrMul Prf.hyp0 (.eqRefl R'))
      (.eqRefl k)) (.eqRefl (sh j))) ?_)
    exact hyp.allImpOpen.wk

private theorem commute (a b : ZT n) (u v : QT n) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b u v) (QT.mul a b v u) := by
  apply QT.derive a b
  rw [QT.toQ_mul,QT.toQ_mul,_root_.mul_comm]

theorem product_diagonal_right (X D W : QBody) (a b : ZT n) (L R i i' j l x z w : PTm n)
    (hj : Γ ⊢[PRAAx] lt j L) (hl : Γ ⊢[PRAAx] lt l R)
    (hyp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift R) ⟶
      QT.eqFm (X.cell (Syn.shift i) (Syn.shift j*Syn.shift R+var 0) (Syn.shift x))
        (W.cell (Syn.shift i') (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] QT.eqFm (product X (diagonal D) a b (L*R) i (j*R+l) x (diagonalArgs R z))
      (product W D a b R i' l w z) := by
  refine sum_block _ _ L R j _ _ hj ?_
  ipra_enter [_hs] with [hl,hyp] using [QT.eqFm,cell,val,ZT.subst_eq,ZB.subst_val]
  simp only [InductTactics.subst_up_shift_raw] at hyp
  refine .allImpI ?_
  simp only [termArgs,diagonalArgs,subst_args,subst_pairT,PTm.subst_mul,PTm.subst_add]
  ipra_scope [s,k] sh Δ shifting [R,j,l,z,x,w]
  let c := liftZ (liftZ a)
  let d := liftZ (liftZ b)
  have p := diagonal_at (Γ := Δ) D R' z' s k j' l' Prf.hyp0 (Order.shift_lt hl).wk
  have q := terms_at (Γ := Δ) W D c d (sh i') l' w' z' k
  refine qt_trans (terms_at X (diagonal D) c d (sh i) (j'*R'+l') x' _ (s*R'+k))
    (qt_trans (commute c d _ _) (select_term c d s j' _ _ _ _ _ p ?_ (qt_trans q (commute c d _ _))))
  refine .impI (qt_trans (X.cell_congr x' (.eqRefl (sh i)) (congrAdd (congrMul Prf.hyp0 (.eqRefl R'))
    (.eqRefl k))) ?_)
  exact hyp.allImpOpen.wk

#print axioms diagonal_at
#print axioms sum_block
#print axioms product_diagonal_left
#print axioms product_diagonal_right

end LeanProofs.IPRA.QBody
