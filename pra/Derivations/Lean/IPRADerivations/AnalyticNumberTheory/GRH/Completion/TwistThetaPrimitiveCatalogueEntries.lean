import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaScheduledPrimitiveScores
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.EvalTactics

/-! The actual detector score matrix. Its first index is the zero-based
prime row and its second index is the augmented character catalogue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueEntries

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add)
open RationalFiniteFubini (row)
open Riemann.ZeroTest (selectAt selectAt_of_eq_zero selectAt_of_eq_succ)
open GeneratedExponentTables (count)
open TwistThetaDetectorSchedule (timeCutoff)
open TwistThetaTruncationGrid (coefficientCutoff rootScale)
open TwistThetaDetectorGrid (panelCount meshFactor)
open TwistThetaDetectorSamples (gridData samplePanels harmonicWeight)
open TwistThetaDetectorFubini (weightedEntries)
open TwistThetaCharacterAmplitudes (characterBody mobiusCharacterBody)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaRetainedPrimitiveData (thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chartAtTime (T j p x z : PTm n) : PTm n :=
  let N := coefficientCutoff T
  let K := meshFactor T N
  pairT (panelCount K T) (gridData N K T j p x z (rootScale T))

def chart (q k h j p x z : PTm n) : PTm n := chartAtTime (timeCutoff q k h) j p x z

def scoreAt (f : PTm 2) (i a : PTm n) : PTm n :=
  row (weightedEntries (samplePanels f) harmonicWeight) i (fstT a) (sndT a)

def pairedScore (f g : PTm 2) (i a : PTm n) : PTm n := add (scoreAt f i a) (scoreAt g i a)

def retainedChart (q k h o s p z : PTm n) : PTm n :=
  chart q k h (thetaParity q o) p (TwistThetaRetainedPrimitiveData.data q o s) z

def principalChart (q k h p z : PTm n) : PTm n := chart q k h one p zero z

ipra_subst chartAtTime [coefficientCutoff, rootScale]
ipra_subst chart
ipra_subst scoreAt
ipra_subst pairedScore
ipra_subst TwistThetaRetainedPrimitiveData.data [RetainedCharacterDyadicRadius.phaseClock,
  CharacterRootPhaseCutoffs.phasePrecisionFloor]
ipra_subst thetaParity
ipra_subst retainedChart
ipra_subst principalChart

def entry (i o q k h s p z : PTm n) : PTm n :=
  selectAt (eqb o (count q))
    (pairedScore characterBody mobiusCharacterBody i (retainedChart q k h o s p z))
    (pairedScore plainBody mobiusBody i (principalChart q k h p z))

ipra_subst entry

def catalogueData (q k h s p z : PTm n) : PTm n := pairT (pairT q k) (pairT (pairT h s) (pairT p z))

ipra_subst catalogueData

def scores : PTm 3 :=
  let a := fstT (var 2)
  let b := fstT (sndT (var 2))
  let c := sndT (sndT (var 2))
  entry (var 0) (var 1) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)

theorem entry_at (i o q k h s p z : PTm n) :
    Γ ⊢[PRAAx] inst3 scores i o (catalogueData q k h s p z) ≐ entry i o q k h s p z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, o, catalogueData q k h s p z] scores ≐ _
  simp only [scores, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  let a := pairT q k
  let b := pairT h s
  let c := pairT p z
  have left := fst_pair (Γ := Γ) a (pairT b c)
  have tail := snd_pair (Γ := Γ) a (pairT b c)
  have middle := (congrFst tail).eqTrans (fst_pair b c)
  have right := (congrSnd tail).eqTrans (snd_pair b c)
  ipra_congr (entry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl i, .eqRefl o, (congrFst left).eqTrans (fst_pair q k),
      (congrSnd left).eqTrans (snd_pair q k), (congrFst middle).eqTrans (fst_pair h s),
      (congrSnd middle).eqTrans (snd_pair h s), (congrFst right).eqTrans (fst_pair p z),
      (congrSnd right).eqTrans (snd_pair p z)] using [a, b, c, catalogueData]

theorem retained_entry (i o q k h s p z : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] inst3 scores i o (catalogueData q k h s p z) ≐
      pairedScore characterBody mobiusCharacterBody i (retainedChart q k h o s p z) :=
  (entry_at i o q k h s p z).eqTrans (selectAt_of_eq_zero _ _ (eqb_of_ne (Common.ne_of_lt ho)))

theorem principal_entry (i o q k h s p z : PTm n) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    Γ ⊢[PRAAx] inst3 scores i o (catalogueData q k h s p z) ≐
      pairedScore plainBody mobiusBody i (principalChart q k h p z) :=
  (entry_at i o q k h s p z).eqTrans (selectAt_of_eq_succ _ _ (eqb_of_eq ho))

theorem score_at_chart (f : PTm 2) (i q k h j p x z : PTm n) :
    let T := timeCutoff q k h
    let N := coefficientCutoff T
    let K := meshFactor T N
    Γ ⊢[PRAAx] scoreAt f i (chart q k h j p x z) ≐
      row (weightedEntries (samplePanels f) harmonicWeight) i (panelCount K T)
        (gridData N K T j p x z (rootScale T)) := by
  intro T N K
  let P := panelCount K T
  let d := gridData N K T j p x z (rootScale T)
  let values := weightedEntries (samplePanels f) harmonicWeight
  change Γ ⊢[PRAAx] row values i (fstT (pairT P d)) (sndT (pairT P d)) ≐ row values i P d
  ipra_congr (row values (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl i, fst_pair P d, snd_pair P d]

def retainedChartAtTime (q T o s p z : PTm n) : PTm n :=
  chartAtTime T (thetaParity q o) p (TwistThetaRetainedPrimitiveData.data q o s) z

def principalChartAtTime (T p z : PTm n) : PTm n := chartAtTime T one p zero z

ipra_subst retainedChartAtTime
ipra_subst principalChartAtTime

def entryAtTime (i o q T s p z : PTm n) : PTm n :=
  selectAt (eqb o (count q))
    (pairedScore characterBody mobiusCharacterBody i (retainedChartAtTime q T o s p z))
    (pairedScore plainBody mobiusBody i (principalChartAtTime T p z))

ipra_subst entryAtTime

def catalogueDataAtTime (q T s p z : PTm n) : PTm n :=
  pairT (pairT q T) (pairT s (pairT p z))

ipra_subst catalogueDataAtTime

/-- The same primitive rows, indexed by a supplied time cutoff. -/
def scoresAtTime : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  let c := sndT b
  entryAtTime (var 0) (var 1) (fstT a) (sndT a) (fstT b) (fstT c) (sndT c)

theorem entry_at_time (i o q T s p z : PTm n) :
    Γ ⊢[PRAAx] inst3 scoresAtTime i o (catalogueDataAtTime q T s p z) ≐
      entryAtTime i o q T s p z := by
  change Γ ⊢[PRAAx] Syn.subst ![i, o, catalogueDataAtTime q T s p z] scoresAtTime ≐ _
  simp only [scoresAtTime, subst_entryAtTime, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_pair_simp using [catalogueDataAtTime]

theorem retained_entry_at_time (i o q T s p z : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] inst3 scoresAtTime i o (catalogueDataAtTime q T s p z) ≐
      pairedScore characterBody mobiusCharacterBody i (retainedChartAtTime q T o s p z) :=
  (entry_at_time i o q T s p z).eqTrans (selectAt_of_eq_zero _ _ (eqb_of_ne (Common.ne_of_lt ho)))

theorem principal_entry_at_time (i o q T s p z : PTm n) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    Γ ⊢[PRAAx] inst3 scoresAtTime i o (catalogueDataAtTime q T s p z) ≐
      pairedScore plainBody mobiusBody i (principalChartAtTime T p z) :=
  (entry_at_time i o q T s p z).eqTrans (selectAt_of_eq_succ _ _ (eqb_of_eq ho))

#print axioms retained_entry_at_time
#print axioms principal_entry_at_time

#print axioms retained_entry
#print axioms principal_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrimitiveCatalogueEntries
