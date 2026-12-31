import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFullFrame

/-! # Packing a regular cyclotomic matrix into coefficient rows

For each block, store the image of 1. The source reads these
columns directly. The target reconstructs the whole matrix when
the original action commutes with scalar multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.QBody (qt_trans qt_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def packBody (F : QBody) (order size args : PTm 2) : QT 4 :=
  let m := phi (inst2 order zero (var 3))
  let U := inst2 size zero (var 3)
  F.cell (quo (var 1) U*m+var 0) (rem (var 1) U*m+zero) (inst2 args (var 2) (var 3))

def pack (F : QBody) (order size args : PTm 2) := QBody.bundle (packBody F order size args)

theorem pack_at (F : QBody) (order size args : PTm 2) (P U p x y i j h : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hy : Γ ⊢[PRAAx] inst2 args p x ≐ y) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((pack F order size args).cell (i*U+j) h (pairT p x))
      (F.cell (i*phi P+h) (j*phi P+zero) y) := by
  have t := QBody.bundle_at (Γ := Γ) (packBody F order size args) h ![i*U+j,p,x]
  simp only [packBody,QBody.cell,QBody.val,ZB.subst_val,subst_pairT,PTm.subst_add,
    PTm.subst_mul,PTm.subst_zero,quo,rem,subst_ap2,phi,subst_inst2] at t
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  have d := div_mod_unique_at pos (congrAdd (mul_comm i U) (.eqRefl j)) hj
  have q := (congrAp2 quoF (.eqRefl (i*U+j)) hu).eqTrans d.andE₁
  have r := (congrAp2 remF (.eqRefl (i*U+j)) hu).eqTrans d.andE₂
  have m := congrAp2 (sumF totBody) ho ho
  have row := congrPairT (congrAdd (congrMul q m) (.eqRefl h)) hy
  have col := congrAdd (congrMul r m) (.eqRefl zero)
  exact qt_trans t (.andI (ZT.derive (ZB.toZ_val_congr F.re col row))
    (ZT.derive (ZB.toZ_val_congr F.im col row)))

theorem source_pack (F : QBody) (order size args : PTm 2) (P U V p x y s j : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hy : Γ ⊢[PRAAx] inst2 args p x ≐ y) (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((source (pack F order size args)).cell s j (pairT p (frameArgs P V U x)))
      (F.cell s (j*phi P+zero) y) := by
  have d := ZB.rowMajor_index U (phi P) s hs
  have split := d.andE₂.andE₂
  let B := pack F order size args
  refine qt_trans ((source B).cell_congr _ split (.eqRefl j))
    (qt_trans (source_at B P V U x p _ j _ d.andE₂.andE₁) ?_)
  exact qt_trans (pack_at F order size args P U p x y _ j _ ho hu hy hj)
    (qt_symm (F.cell_congr y split (.eqRefl _)))

theorem target_pack (F : QBody) (order size args : PTm 2) (a b : ZT n)
    (P U V p x y s j l : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hy : Γ ⊢[PRAAx] inst2 args p x ≐ y) (hp : Γ ⊢[PRAAx] le one P)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (hj : Γ ⊢[PRAAx] lt j U)
    (hl : Γ ⊢[PRAAx] lt l (phi P)) (g : Γ ⊢[PRAAx] respects F a b P U U l y) :
    Γ ⊢[PRAAx] QT.eqFm ((target (pack F order size args)).cell s (j*phi P+l)
      (pairT p (frameArgs P U V x))) (F.cell s (j*phi P+l) y) := by
  let B := pack F order size args
  refine columns_equal _ _ _ _ _ _ _ _ _ _ _ _ hp hl hs hj
    (target_respects B a b P U V l x p hp hl) g ?_
  ipra_enter [hr] with [ho,hu,hy,hp,hj] using [frameArgs,subst_pairT,subst_inst2,phi]
  ipra_scope r sh Δ
  exact qt_trans (qt_symm (source_full B (sh P) (sh V) (sh U) (sh x) (sh p) r (sh j) hp hr))
    (source_pack F order size args _ _ _ _ _ _ _ _ ho hu hy hr hj)

#print axioms pack_at
#print axioms source_pack
#print axioms target_pack

end LeanProofs.IPRA.Analysis.CyclotomicFrame
