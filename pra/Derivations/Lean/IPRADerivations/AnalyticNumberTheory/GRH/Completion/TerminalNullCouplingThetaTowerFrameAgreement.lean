import IPRADerivations.Algebra.FiniteSeries.WordBlockReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFrameJet
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Reading a cleared coefficient of the lifted Fourier frame

Compare a signed numerator and denominator by multiplication in the
tower. The power of its parameter detects integrality before the
denominator is inverted. The same comparison then gives the top entry. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open MinorSubst (degreeWord volume)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)

variable {M : PRAModel} {x : M.V}

/-- The comparison uses the reduced code of p^(d + ⌊d/D⌋) times y.
No divisibility test on its denominator is part of the input. -/
def frameAgreement (v : FamilyNetwork 1) (b d D c u H k Cr r h j y : PTm 1) : Fm PTm 1 :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let A := fieldSequence v.p c N
  let R := towerRelation v d F N A D U
  let X := towerParameter v d F N A D c zero U
  let L := volume v.Q b v.m
  let q := pw v.p (d+d)
  let P := towerFrameForms v.p d c N D U H v.Q b v.m H k
  let Y := curveProgram (matrixProgram q F R zero d L P) v.p (d+d) F R zero X d L r h (var 0)
  blockAgreement v.p d F R zero D X U y
    (entry (residualProduct Y q F R zero v.p d L Cr ((b*v.m)*H)
      (fourierWeights H b v.m (H*(k*k))) (var 0)) (FiniteSeries.wordIndex d L j d))

theorem frame_readback {v : FamilyNetwork 1} {b d D c u H k Cr r h j y : PTm 1}
    (hp : prime v.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hD : le one D ∈ theory M x) (hc : le two c ∈ theory M x)
    (hu : neg (dvd v.p u) ∈ theory M x)
    (hi : degreeWord d (volume v.Q b v.m) j d ∈ theory M x)
    (eq : frameAgreement v b d D c u H k Cr r h j y ∈ theory M x) :
    integral v.p (multiply (natCode (pw v.p (d+quo d D))) y) ∈ theory M x ∧
      frameTop v b d D c u H k Cr r h j y ∈ theory M x := by
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit v d F u
  let V := towerScalarUnit v d F (ModularArithmetic.primePowerInverse v.p (d+d) u)
  let A := fieldSequence v.p c N
  let R := towerRelation v d F N A D U
  let X := towerParameter v d F N A D c zero U
  let L := volume v.Q b v.m
  let q := pw v.p (d+d)
  let P := towerFrameForms v.p d c N D U H v.Q b v.m H k
  let Y := curveProgram (matrixProgram q F R zero d L P) v.p (d+d) F R zero X d L r h (var 0)
  have big := ipra_fact [hD] => le_congr (one_mul c) (.eqRefl _) (mul_le_mul_right c hD)
  have hF := ipra_fact [hc,big] => le_trans hc big
  have inv := frame_inverse_pair N hp hd hF hu
  have read := ipra_fact [hp,hd,hD,hF,big,inv,hi,eq] =>
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let size := Order.succ_le_succ (le_trans big (le_succ_self F))
    let root := tower_parameter_power_monic v.p (d+d) F N A D c zero U hq hF (.eqRefl _)
      (le_refl _) size (field_sequence_lead v.p c N q size hq)
      (monic_word_seq_high_dvd v.p c (polynomial v.p c) N q)
    word_product_of_block_agreement v.p d F R zero D X U V L
      (wordDilation q F d L v.p (wordTable d L q F Cr))
      (weightedProduct Y q F R zero (wordLength d L) ((b*v.m)*H)
        (fourierWeights H b v.m (H*(k*k))) (var 0))
      j y hp hd (le_trans Common.one_le_two hF) root.andE₁ hD hi root.andE₂ inv eq
  exact mem_and_iff.mp read

#print axioms frame_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
