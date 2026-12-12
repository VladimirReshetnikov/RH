import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkDeviation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelScale

/-! The prescribed first-moment scale pays the identity Gram cost.
An error with squared energy at most d increases b²d to (b+h)²d. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_add positive_natural
  subst_positive)
open SpreadMatrixCompression (energy)
open SpreadGramError (deviation)
open SpreadRamifiedBudget (accuracy)
open SpreadLevelScale (halfError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem regroup (b h x y z : PTm n) :
    Γ ⊢[PRAAx] qadd (balance b h x y z) (qmul (qmul (qadd b h) h) (qsub z y)) ≐
      qsub (qmul (qmul (qadd b h) (qadd b h)) z) x := by
  unfold balance
  ipra_gauss_eq

theorem estimate (C d b h : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h)
    (small : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy (deviation C d b h) d d))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint ((b+h)*(b+h)*d)) (energy C d d)) := by
  have e := square_bound C d b h hd hh
  have t := positive_multiply _ _ (positive_multiply _ _
    (positive_add _ _ (positive_natural b) (positive_natural h)) (positive_natural h)) small
  have j := positive_congr (regroup _ _ _ _ _) (positive_add _ _ e t)
  have a := natural_point_add (Γ := Γ) b h
  have v := (qmul_congr a a).eqTrans (natural_point_mul _ _)
  have w := (qmul_congr v (.eqRefl (naturalPoint d))).eqTrans (natural_point_mul _ _)
  exact positive_congr (SpreadGramError.sub_congr w (.eqRefl _)) j

theorem payment (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 9) b) :
    let A := accuracy b
    let h := halfError b + halfError b
    Γ ⊢[PRAAx] le one h ⋏ le ((A*A+h)*(A*A+h)) (two*A*A*A*A) := by
  intro A h
  have fit := SpreadLevelScale.reserve b (by ipra_le! with [hb])
  have t : Γ ⊢[PRAAx] le h A := by
    unfold h
    ipra_le! with [fit.andE₂]
  have ha : Γ ⊢[PRAAx] le (num 3) A := by
    unfold A accuracy
    ipra_le! with [hb]
  refine .andI (by unfold h; ipra_le! with [fit.andE₁]) ?_
  refine le_trans (Common.mul_le_mul (add_le_add_left (A*A) t) (add_le_add_left (A*A) t)) ?_
  ipra_le 𝔞 A*𝔞 A*((𝔞 A+1)*sl ha+2)

theorem identity_bound (C d b : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le (num 9) b) :
    let A := accuracy b
    let h := halfError b + halfError b
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy (deviation C d (A*A) h) d d))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (two*A*A*A*A*d)) (energy C d d))) := by
  intro A h small
  have bound := payment _ hb
  have e := estimate C d (A*A) h hd bound.andE₁ small
  have t := SpreadGramError.natural_order _ _ (mul_le_mul_right d bound.andE₂)
  have join (x y z : PTm n) : Γ ⊢[PRAAx] qadd (qsub x y) (qsub y z) ≐ qsub x z := by
    ipra_gauss_eq
  exact positive_congr (join _ _ _) (positive_add _ _ t e)

#print axioms identity_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung
