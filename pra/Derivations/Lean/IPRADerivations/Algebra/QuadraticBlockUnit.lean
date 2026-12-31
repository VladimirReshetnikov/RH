import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.Foundations.SignedRowMajor

/-! # Matrix units with a quadratic block

Index the input basis by (u V + v) R + k. The selected block
at (u, v) is Dₖ and all other blocks vanish. The extra local
parameter p leaves the basis unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockUnitArgs (V R x : PTm n) := pairT V (pairT R x)

private def unitBlock (D : QBody) (V R x t a b : PTm n) :=
  let s := quo t R
  let δ := eqb (quo a R) (quo s V) * eqb (quo b R) (rem s V)
  scale (ZT.ofNat δ) (D.cell (rem a R) (rem b R) (pairT (rem t R) x))

def blockUnit (D : QBody) : QBody :=
  bundle (k := 5) (unitBlock D (var 4) (var 5) (var 6) (var 3) (var 1) (var 0))

private theorem block_unit_read (D : QBody) (V R x p t a b : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((blockUnit D).cell a b (pairT p (pairT t (blockUnitArgs V R x))))
      (unitBlock D V R x t a b) := by
  have e := bundle_at (Γ := Γ) (k := 5)
    (unitBlock D (var 4) (var 5) (var 6) (var 3) (var 1) (var 0)) b ![a,p,t,V,R,x]
  simp only [unitBlock,scale,cell,val,ZT.subst_mul,ZT.subst_ofNat,PTm.subst_mul,subst_eqb,
    quo,rem,subst_ap2,ZB.subst_val,subst_pairT] at e
  exact e

theorem block_unit_at (D : QBody) (V R x p u v k i h j l : PTm n)
    (hv : Γ ⊢[PRAAx] lt v V) (hk : Γ ⊢[PRAAx] lt k R)
    (hh : Γ ⊢[PRAAx] lt h R) (hl : Γ ⊢[PRAAx] lt l R) :
    Γ ⊢[PRAAx] QT.eqFm ((blockUnit D).cell (i*R+h) (j*R+l)
      (pairT p (pairT ((u*V+v)*R+k) (blockUnitArgs V R x))))
      (scale (ZT.ofNat (eqb i u * eqb j v)) (D.cell h l (pairT k x))) := by
  have hr := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hk)
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hv)
  have a := div_mod_unique_at hr (congrAdd (mul_comm i R) (.eqRefl h)) hh
  have b := div_mod_unique_at hr (congrAdd (mul_comm j R) (.eqRefl l)) hl
  have c := div_mod_unique_at hr (congrAdd (mul_comm (u*V+v) R) (.eqRefl k)) hk
  have d := div_mod_unique_at hn (c.andE₁.eqTrans (congrAdd (mul_comm u V) (.eqRefl v))) hv
  have δ := ZT.ofNat_congr (congrMul (Common.congrEqb a.andE₁ d.andE₁) (Common.congrEqb b.andE₁ d.andE₂))
  have e := congrPairT a.andE₂ (congrPairT c.andE₂ (.eqRefl x))
  have t := block_unit_read (Γ := Γ) D V R x p ((u*V+v)*R+k) (i*R+h) (j*R+l)
  refine .andI (ZT.eq_trans t.andE₁ ?_) (ZT.eq_trans t.andE₂ ?_)
  · apply ZT.derive
    simp only [unitBlock,scale,cell,val,ZT.toZ_mul,ZT.toZ_eq δ,ZB.toZ_val_congr D.re b.andE₂ e]
  · apply ZT.derive
    simp only [unitBlock,scale,cell,val,ZT.toZ_mul,ZT.toZ_eq δ,ZB.toZ_val_congr D.im b.andE₂ e]

#print axioms block_unit_at

end LeanProofs.IPRA.QBody
