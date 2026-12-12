import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingInteger

/-! The integer coefficient on one translate is the real part of
its actual Gaussian weight at the fourth power of the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_represents represents)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (re_mul)
open ComplexLogarithmRemainder (normSq normSq_eval)
open SpreadRealTrace (reads change_read accumulate)
open SpreadGramEntries (Coordinates)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedTable (translate subst_translate reference_at panel subst_panel panel_at
  gram_at numerator_at)
open SpreadPositiveType (crossGram subst_crossGram weight)
open SpreadTranslatedMoment (fourth subst_fourth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem squared (u v D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] represents u v D) :
    Γ ⊢[PRAAx] reads (qmul (point u) u) (ZT.ofNat (normSq v)) (D*D) := by
  have r := qmul_represents _ _ _ _ _ _ hd hd (point_represents _ _ _ hd h) h
  refine change_read (.eqRefl _) ?_ r.andE₁
  rw [ZT.toZ_ofNat,normSq_eval,re_mul,re_conjugate,im_conjugate]
  ring

variable (X : Coordinates) (T : PTm 3) (G L d y R s : PTm n)
  (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G)
  (hL : Γ ⊢[PRAAx] target y ≐ L)
  (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
  (hR : Γ ⊢[PRAAx] le one R)
  (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
  (hD : Γ ⊢[PRAAx] le one d)
  (hs : Γ ⊢[PRAAx] lt s G)

include hG hL hd hR ref hD hs

theorem term (t : PTm n) (ht : Γ ⊢[PRAAx] lt t (d*d)) :
    let A := crossGram (translate T L d zero y) (translate T L d s y) L d
    Γ ⊢[PRAAx] reads (inst2 SpreadPairingFlat.body t (SpreadPairingFlat.data A A d))
      ((ZB.ofNat (body X)).val t (pairT d (pairT s y))) (fourth R) := by
  have h0 : Γ ⊢[PRAAx] lt zero G := le_trans (Common.one_le_succ _) hs
  have hi := (div_mod_at (x := t) (Common.pos_of_one_le hD)).andE₂
  have hj := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD) ht
  have r := gram_at X _ _ L G d zero s _ R _ _
    (panel_at _ _ _ _ _ _ _ _ _ ref h0) (panel_at _ _ _ _ _ _ _ _ _ ref hs) hR hi hj hs
  have e := (BlockSum.flat_at (entries X) t d (pairT s y)).eqTrans
    ((entries_at X G d y hG hd s _ _).eqTrans
      ((reference_at X G L d _ s _ y hG hL hd).eqTrans (numerator_at _ _ _)))
  refine change_read (SpreadPairingFlat.body_at _ _ _ _).eqSymm ?_
    (squared _ _ _ (Common.one_le_mul _ _ hR hR) r)
  rw [ZT.toZ_ofNat,← natEq e]
  rw [ZB.toZ_val]
  simp only [ZB.ofNat,body,show ∀ (i y : PTm n), inst2 (zero : PTm 2) i y = zero by simp [inst2],
    Q.mk_zero,map_zero,sub_zero]

theorem coefficient_read :
    Γ ⊢[PRAAx] reads (weight T L d s y) (ZT.ofNat (inst2 (coefficient X) s y)) (fourth R) := by
  let A := crossGram (translate T L d zero y) (translate T L d s y) L d
  have h₂ := Common.one_le_mul _ _ hR hR
  refine change_read (SpreadPairingFlat.expand A A d hD) ?_
    (accumulate SpreadPairingFlat.body (ZB.ofNat (body X)) (d*d)
      (SpreadPairingFlat.data A A d) (pairT d (pairT s y)) _
      (Common.one_le_mul _ _ h₂ h₂) ?_)
  · rw [ZB.toZ_sum_ofNat,ZT.toZ_ofNat,natEq (regroup X G d y hG hd s hD)]
  · ipra_enter [ht] with [hG,hL,hd,hR,ref,hD,hs] using
      [A,subst_target,subst_panel,subst_crossGram,subst_translate,SpreadPairingFlat.subst_data]
    exact term X T _ _ _ _ _ _ hG hL hd hR ref hD hs _ ht

#print axioms coefficient_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveWeight
