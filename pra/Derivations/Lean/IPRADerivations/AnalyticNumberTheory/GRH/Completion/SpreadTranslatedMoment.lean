import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClearedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedCode

/-! The reference moment is the sum of squared Gaussian cross Gram
entries with translate zero on the left. Clearing the raw entries by
R clears this moment by (R²)². -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (qnormSq_represents)
open RationalArithmetic (represents)
open RationalFiniteSum (sum subst_sum)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (normBody data)
open SpreadGreedyStack (target subst_target)
open SpreadTranslatedTable (correlation subst_correlation reference reference_at panel subst_panel panel_at
  gram_at index numerator_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def summand (T : PTm 3) (G L d y t : PTm n) :=
  correlation T L d zero (quo t (G*d)) (quo (rem t (G*d)) d) (rem (rem t (G*d)) d) y

def payload (G L d y : PTm n) := pairT G (pairT L (pairT d y))

def body (T : PTm 3) : PTm 2 :=
  let u := var 1
  summand T (fstT u) (fstT (sndT u)) (fstT (sndT (sndT u))) (sndT (sndT (sndT u))) (var 0)

def moment (T : PTm 3) (G L d y : PTm n) := sum (body T) (d*(G*d)) (payload G L d y)

def fourth (R : PTm n) := R*R*(R*R)

ipra_subst summand
ipra_subst payload
ipra_subst moment
ipra_subst fourth

theorem read (T : PTm 3) (G L d y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (body T) t (payload G L d y) ≐ summand T G L d y t := by
  ipra_eval [body,payload,subst_summand]

theorem cell (X : Coordinates) (T : PTm 3) (G L d y R i h j : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
    (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
    (hi : Γ ⊢[PRAAx] lt i d) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] represents (correlation T L d zero i h j y)
      (ZT.ofNat (inst2 (reference X) (i*(G*d)+(h*d+j)) y)) (fourth R) := by
  have h0 : Γ ⊢[PRAAx] lt zero G := le_trans (Common.one_le_succ _) hh
  have e := gram_at X _ _ L G d zero h _ R i j
    (panel_at _ _ _ _ _ _ _ _ _ ref h0) (panel_at _ _ _ _ _ _ _ _ _ ref hh) hR hi hj hh
  have num := (reference_at X G L d i h j y hG hL hd).eqTrans (numerator_at _ _ _)
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (qnormSq_represents _ _ _ (Common.one_le_mul _ _ hR hR) e)
  exact ZT.derive (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq num])

theorem entry (X : Coordinates) (T : PTm 3) (G L d y R t : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
    (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
    (hD : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] lt t (d*(G*d))) :
    Γ ⊢[PRAAx] represents (inst2 (body T) t (payload G L d y))
      (ZT.ofNat (inst2 (reference X) t y)) (fourth R) := by
  have hN := Common.pos_of_one_le (Common.one_le_mul _ _
    (le_congr (.eqRefl _) hG (Common.one_le_succ _)) hD)
  have first := div_mod_at (x := t) hN
  have second := div_mod_at (x := rem t (G*d)) (Common.pos_of_one_le hD)
  have hi := Division.quo_lt_of_lt_mul hN (lt_congr (.eqRefl _) (mul_comm _ _) ht)
  have hh := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD)
    (lt_congr (.eqRefl _) (mul_comm _ _) first.andE₂)
  have pos := first.andE₁.eqTrans (congrAdd (mul_comm _ _) (second.andE₁.eqTrans
    (congrAdd (mul_comm _ _) (.eqRefl _))))
  refine scalar_congr (read T G L d y t).eqSymm ?_ (.eqRefl _)
    (cell X T G L d y R _ _ _ hG hL hd hR ref hi hh second.andE₂)
  exact ZT.derive (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (congrInst2 (reference X) pos (.eqRefl y))])

theorem cleared (X : Coordinates) (T : PTm 3) (G L d y R : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hL : Γ ⊢[PRAAx] target y ≐ L)
    (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) (hR : Γ ⊢[PRAAx] le one R)
    (ref : Γ ⊢[PRAAx] panel X T G L d (pairT zero y) y R)
    (hD : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] represents (moment T G L d y)
      (ZT.ofNat (ap2 (sumF (reference X)) (d*(G*d)) y)) (fourth R) := by
  have h2 := Common.one_le_mul _ _ hR hR
  refine SpreadClearedSum.fold (body T) (reference X) _ _ _ _ (Common.one_le_mul _ _ h2 h2) ?_
  ipra_enter [ht] with [hG,hL,hd,hR,ref,hD] using [subst_target,subst_panel,subst_payload]
  exact entry X T _ _ _ _ _ _ hG hL hd hR ref hD ht

#print axioms cleared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslatedMoment
