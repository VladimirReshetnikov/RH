import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetRowTotals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumnUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportTable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportAction

/-! # Exact residual price on the supported sites

Only the weight at a marked site enters the residual price. A short
odd hit excludes minus one from the support, so the same off-weight
works at every marked site. The singleton term uses only class one. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NonzeroEntries (body_at count)
open ReducedResidues (labels label subst_label)
open Totient (phi)
open ModularArithmetic.OppositeResidueLists (selected_zero minusList subst_minusList)
open TerminalNullChoice (marked)
open TerminalNullChoice.Stage (level baseShift table table_at column_reads columnOffset subst_columnOffset)
open PrimeRemainderPlaceWeights (weight_unselected offWeight subst_offWeight placeWeight)
open EvenPowerSupport (supportTable subst_supportTable supportCount excludes_minus)
open ClassOneMarks (markedMask markedCount marked_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tail_read {A W m h g Q s : PTm n} (M j r : PTm n)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] tailPart M (entry (table A W m h j g Q) s) r (level m h j) ≐
      marked M * (entry A s + r * (entry W s + columnOffset m h j g)) := by
  have rd := column_reads (entry A s) (entry W s) m h j g zero hm hh room
  ipra_rw [table_at _ _ _ _ _ _ _ _ hs] using [subst_tailPart]
  unfold tailPart
  ipra_rw [rd.andE₁,rd.andE₂.andE₁,eqb_of_eq (.eqRefl zero),Common.mul_one_right]

theorem supported_weight {p q i D places s : PTm n} (x N b M : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q) (rows : Γ ⊢[PRAAx] minusList q places)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let m := entry (supportTable p q (succ (two*i)) D M) s
    Γ ⊢[PRAAx] marked m * placeWeight (TerminalOriginalPrimeGain.selected places (label D s)) x N b ≐
      marked m * offWeight x N b := by
  intro m
  ipra_rcases eq_or_ne (rem (label D s + one) q) zero as bad | off with [hq,hit,hs,rows]
  · have gone := (EvenPowerSupport.table_at p q (succ (two*i)) D M s hs).eqTrans
      ((congrMul (excludes_minus p q i _ hq hit bad) (.eqRefl _)).eqTrans (zero_mul _))
    have z := Common.eqb_compl_zero_of_eq gone
    exact (mul_eq_zero_of_left z).eqTrans (mul_eq_zero_of_left z).eqSymm
  · exact congrMul (.eqRefl _) (weight_unselected _ _ _ _ (selected_zero rows off))

theorem support_tail_at {p q i D places m h g s : PTm n} (x N b j M r : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q) (rows : Γ ⊢[PRAAx] minusList q places)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one))
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let u := entry (supportTable p q (succ (two*i)) D M) s
    Γ ⊢[PRAAx] tailPart u (entry (stageCounts D q places x N b m h j g) s) r (level m h j) ≐
      x*b*markedMask q (label D s) u + r*(offWeight x N b + columnOffset m h j g)*marked u := by
  intro u
  have aw : Γ ⊢[PRAAx] weightAt (residueOrders D q x b) (residueWeights D places x N b)
      (labels D) q places x N b s := by
    have reads := actual_weights (Γ := Γ) D q places x N b
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  unfold stageCounts
  refine (tail_read _ _ _ hm hh room hs).eqTrans ?_
  ipra_rw [aw.andE₁,aw.andE₂]
  let bit := TerminalOriginalPrimeGainSum.classOneMask q (entry (labels D) s)
  let w := placeWeight (TerminalOriginalPrimeGain.selected places (entry (labels D) s)) x N b
  have weight : Γ ⊢[PRAAx] marked u * w ≐ marked u * offWeight x N b :=
    supported_weight x N b M hq rows hit hs
  change Γ ⊢[PRAAx] marked u * (bit*(x*b) + r*(w+columnOffset m h j g)) ≐
    x*b*(bit*marked u) + r*(offWeight x N b + columnOffset m h j g)*marked u
  ipra_lc 𝔞 r * natEq weight

theorem support_tail {p q i D places m h g : PTm n} (x N b j M r : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q) (rows : Γ ⊢[PRAAx] minusList q places)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one))
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g)) :
    let e := succ (two*i)
    let A := supportTable p q e D M
    Γ ⊢[PRAAx] tailTotal A (stageCounts D q places x N b m h j g) r (level m h j) (phi D) ≐
      x*b*markedCount q D A + r*(offWeight x N b + columnOffset m h j g)*supportCount p q e D M := by
  dsimp only
  unfold tailTotal markedCount supportCount count
  ipra_sum_lin on (phi D) [hs] with [hq,rows,hit,hm,hh,room] using [subst_supportTable,subst_stageCounts,
    TerminalNullChoice.Stage.subst_level,subst_columnOffset,subst_offWeight,subst_minusList,
    TerminalNullChoice.Stage.subst_baseShift,phi,pw,dvd,rem]
  ipra_rw [tail_part_at,marked_at,body_at]
  exact support_tail_at _ _ _ _ _ _ hq rows hit hm hh room hs

#print axioms tail_read
#print axioms supported_weight
#print axioms support_tail_at
#print axioms support_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
