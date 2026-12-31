import IPRADerivations.Algebra.QuadraticBinomial
import IPRADerivations.Foundations.BlockCoordinates

/-! # Diagonal arrays of two-term polynomials

Slot iU+j stores the polynomial for entry (i,j), with coefficients
in ascending order. Both the diagonal and its transpose use the
same pair of programs, indexed by the column of the diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open LeanProofs.IPRA.Foundations.BlockCoordinates (address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maskedPair (A B : QBody) (i j d h z : PTm n) :=
  let e := ZT.ofNat (eqb i j)
  twoTerms (scale e (A.val j z)) (scale e (B.val j z)) zero d h

private def pairBody (A B : QBody) (size offset : PTm 2) : QT 4 :=
  let U := inst2 size zero (var 3)
  maskedPair A B (quo (var 1) U) (rem (var 1) U) (inst2 offset zero (var 3))
    (var 0) (pairT (var 2) (var 3))

def pairDiagonal (A B : QBody) (size offset : PTm 2) := bundle (pairBody A B size offset)

theorem pair_at (A B : QBody) (size offset : PTm 2) (U d p x i j h : PTm n)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hd : Γ ⊢[PRAAx] inst2 offset zero x ≐ d)
    (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] QT.eqFm ((pairDiagonal A B size offset).cell (i*U+j) h (pairT p x))
      (maskedPair A B i j d h (pairT p x)) := by
  have e := bundle_at (Γ := Γ) (pairBody A B size offset) h ![i*U+j,p,x]
  simp only [pairBody,maskedPair,twoTerms,scale,QT.add,val,ZT.subst_mul,ZT.subst_add,
    ZT.subst_ofNat,ZB.subst_val,subst_eqb,subst_inst2,subst_pairT,rem,quo,subst_ap2,
    PTm.subst_zero,Syn.subst_var] at e
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have r := div_mod_unique_at pos (congrAdd (mul_comm i U) (.eqRefl j)) hj
  have u := (congrAp2 quoF (.eqRefl (i*U+j)) hu).eqTrans r.andE₁
  have v := (congrAp2 remF (.eqRefl (i*U+j)) hu).eqTrans r.andE₂
  refine qt_trans e (.andI ?_ ?_) <;>
    simp only [maskedPair,twoTerms,scale,QT.add,val] <;>
    ipra_rw [u,v,hd] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
      ZB.subst_val,subst_eqb,subst_pairT,subst_ap2,subst_inst2] <;>
    exact ZT.eq_refl _

theorem pair_flip (A B : QBody) (i j d h z : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (maskedPair A B j i d h z) (maskedPair A B i j d h z) := by
  ipra_rcases eq_or_ne i j as e | e
  · refine .andI ?_ ?_ <;> simp only [maskedPair,twoTerms,scale,QT.add,val] <;>
      ipra_rw [e] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
        ZB.subst_val,subst_eqb] <;> exact ZT.eq_refl _
  · have t := eqb_of_ne (Order.ne_symm e)
    refine .andI ?_ ?_ <;> apply ZT.derive <;>
      simp [maskedPair,twoTerms,scale,QT.add,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,
        natEq (eqb_of_ne e),natEq t]

theorem flatten_two (A B : QT n) (m i j h d : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hd : Γ ⊢[PRAAx] lt d m) :
    let s := ZT.ofNat (eqb i j)
    Γ ⊢[PRAAx] QT.eqFm (twoTerms (scale s A) (scale s B) zero d h)
      (twoTerms A B (j*m+zero) (j*m+d) (i*m+h)) := by
  intro s
  have u := address i j m h zero hh (le_trans (Common.one_le_succ d) hd)
  have v := address i j m h d hh hd
  refine .andI ?_ ?_ <;> apply ZT.derive <;>
    simp only [twoTerms,QT.add,scale,s,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,
      natEq u,natEq v,Q.mk_mul,map_mul] <;> ring

#print axioms pair_at
#print axioms pair_flip
#print axioms flatten_two

end LeanProofs.IPRA.QBody
