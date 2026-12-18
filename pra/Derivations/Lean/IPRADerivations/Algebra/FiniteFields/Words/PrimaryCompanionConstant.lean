import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCornerReflection
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalConstant
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryCompanion
import IPRADerivations.Algebra.FiniteFields.Words.CompanionRelation
import IPRADerivations.Algebra.FiniteFields.Words.MatrixChart

/-! # The supported companion of a repeated field label -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open WordField (valid base pos)
open WordField.Minimal (powerConstant subst_powerConstant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H A : PTm n}

def primaryPoint (p N d H : PTm n) := chosenCompanion p N N d (companionMatrix p d H)

ipra_subst primaryPoint [subst_chosenCompanion,subst_companionMatrix]

theorem companion_corner (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] rem (corner p d (companionMatrix p d H)+coef p H zero) p ≐ zero := by
  have hd := h.andE₂.andE₁
  have hp := pos h
  have r := row_at (companionMatrix p d H) hp (Common.pred_lt (Common.pos_of_one_le hd)) hd
  have e : Γ ⊢[PRAAx] corner p d (companionMatrix p d H) ≐
      coef p (pneg p (d+monus (WordField.width d) d) H) zero := by
    refine r.eqSymm.eqTrans ?_
    unfold entry
    exact coef_congr (.eqRefl _) (companion_last h) ((IPRA.add_zero _).eqTrans (IPRA.zero_mul _))
  have t := le_trans hd (le_add_right d (monus (WordField.width d) d))
  refine (congrAp2 remF ((IPRA.add_comm _ _).eqTrans (congrAdd (.eqRefl _) e)) (.eqRefl _)).eqTrans ?_
  exact (padd_coef _ _ _ _ hp t).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) (padd_neg _ _ hp _) (.eqRefl _)).eqTrans (coef_zero_word hp _))

theorem primary_single (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one (quo N d)) (hn : Γ ⊢[PRAAx] N ≐ d*quo N d) :
    Γ ⊢[PRAAx] singleCompanion p N N d (companionMatrix p d H) :=
  singleCompanion_power (base h) h.andE₂.andE₁ hr hn (le_refl _) (matrix_lt _ h) (field_chart h) (field_units h)

theorem primaryPoint_supported (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one (quo N d)) (hn : Γ ⊢[PRAAx] N ≐ d*quo N d) :
    Γ ⊢[PRAAx] supportedCompanion p N N d (primaryPoint p N d H) (companionMatrix p d H) :=
  chosen_supported (base h) (primary_single h hr hn)

theorem primaryPoint_coefficient (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one (quo N d)) (hn : Γ ⊢[PRAAx] N ≐ d*quo N d) :
    Γ ⊢[PRAAx] coefficient p N (primaryPoint p N d H) ≐ powerConstant p N d H :=
  chosen_coefficient (base h) h.andE₂.andE₁ hr hn (le_refl _) (matrix_lt _ h)
    (field_chart h) (field_units h) (coef_lt _ _ _ (pos h)) (companion_corner h)

theorem primary_companion_indicator (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one (quo N d)) (hn : Γ ⊢[PRAAx] N ≐ d*quo N d)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (a : Γ ⊢[PRAAx] companion p N A) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H A) (ZT.ofNat (eqb A (primaryPoint p N d H))) := by
  have w : Γ ⊢[PRAAx] primarySupport p N N d H A ≐ eqb A (primaryPoint p N d H) := by
    have e := primaryPoint_supported h hr hn
    have u := primary_single h hr hn
    have hp := base h
    have k := le_congr (.eqRefl _) hn.eqSymm (Common.one_le_mul _ _ h.andE₂.andE₁ hr)
    ipra_cases (eq_or_ne A (primaryPoint p N d H)) as [hit,miss] with [ha,a,e,u,hp,k]
    · ipra_rw [hit,eqb_of_eq (.eqRefl _)] using [subst_primarySupport]
      exact e.andE₂.andE₂
    ipra_cases (primarySupport_cases p N N d H A) as [off,on] with [ha,a,u,hp,k,miss]
    · exact off.eqTrans (eqb_of_ne miss).eqSymm
    exact .botE _ (miss.impE (chosen_unique hp k u (.andI ha (.andI a on))))
  apply ZT.derive
  rw [ZT.toZ_eq (primary_companion h a),ZT.toZ_ofNat,ZT.toZ_ofNat,natEq w]

#print axioms primaryPoint_coefficient
#print axioms primary_companion_indicator

end LeanProofs.IPRA.Algebra.FiniteFields
