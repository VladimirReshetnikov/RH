import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetException
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetSlack

/-! A rational bound for each nonidentity correlation yields a bound on the total panel cost. The profile may vary across translates and is constrained only in total. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveType (weight subst_weight)
open SpreadTranslatedUnitary (recorded subst_recorded)
open SpreadTranslatedMoment (fourth subst_fourth)
open SpreadGramEntries (Coordinates)
open SpreadLinkYoung (deviation_test identity_weight)
open SpreadLinkPayment (main)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def off (S : PTm 3) (f : PTm 2) (G M d y x T b v : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ neg (zero ≐ var 0) ⟶
    positive (qsub
      (naturalPoint (inst2 f (var 0) (Syn.shift x)*unitCost (Syn.shift d) (Syn.shift b)))
      (qmul (naturalPoint (Syn.shift T*Syn.shift v))
        (weight S (Syn.shift M) (Syn.shift d) (var 0) (Syn.shift y)))))
ipra_subst off [Syn.subst_shift,Syn.shift_subst,subst_weight,subst_unitCost]

theorem off_integer (C : Coordinates) (S : PTm 3) (f : PTm 2)
    (G M d y R x T b v : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (hd : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] off S f G M d y x T b v) :
    Γ ⊢[PRAAx] outside (coefficient C) f G y x (T*v) (unitCost d b*fourth R) := by
  unfold outside
  ipra_enter [hg,ne] with [rows,hd] using [subst_unitCost,subst_fourth,subst_recorded]
  have e := (a.allOpen.wk2.impE hg).impE ne
  exact le_congr (.eqRefl _) (mul_assoc _ _ _) (clear_weight C S _ _ _ _ _ _ _ _ rows hd hg e)

theorem amount_eq (C : Coordinates) (G y : PTm n)
    (hd : Γ ⊢[PRAAx] le one (fstT (sndT y))) :
    Γ ⊢[PRAAx] amount C G y ≐ ap2 (sumF (coefficient C)) G y := by
  unfold amount
  apply sum_congr_bounded
  ipra_enter [_hg] with [hd]
  exact SpreadLinkEnergy.coefficient_eq C _ _ hd

theorem profiled (C : Coordinates) (S : PTm 3) (f : PTm 2)
    (G M d y R x T b v : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (ht : Γ ⊢[PRAAx] le one T)
    (room : Γ ⊢[PRAAx] le (two*pw b (num 4)*v) (G*d))
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF f) G x) (T*G))
    (dev : Γ ⊢[PRAAx] deviation_test S M d y b)
    (a : Γ ⊢[PRAAx] off S f G M d y x T b v) :
    Γ ⊢[PRAAx] fits C G y b v (main G d (accuracy b) (accuracy b) R) := by
  have hg := le_congr (.eqRefl _) rows.andE₁ (Common.one_le_succ _)
  have h := apart _ _ _ _ _ _ _ hg (off_integer C S f G M d y R x T b v rows hd a)
  unfold fits
  ipra_rw [amount_eq C G y (le_congr (.eqRefl _) rows.andE₂.andE₂.andE₁.eqSymm hd)]
  exact slack _ _ _ _ _ _ _ _ _ ht room mass (identity_weight C S G M d y R b rows hd hb dev) h

#print axioms off_integer
#print axioms amount_eq
#print axioms profiled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
