import IPRADerivations.Algebra.FiniteSeries.MonicFunctional
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalLocalLog

/-! # Applying a common linear functional to the shifted coefficients

Only one multiplier is needed for the whole degree. The functional
acts after the extra power of the local parameter, so the comparison
must include that shift. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generator_relation_lt)
open LeanProofs.IPRA.Algebra.FiniteSeries (linearFunctionalModP)
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (functionalWeight top_functional)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)
open RationalPrimeDivisibility (agreesAt agree_congr)
open Primes (prime)
open TerminalNullFrame (FamilyNetwork)
open TerminalNullFrame.MinorSubst (degreeWord volume)
open TerminalNullFrame.LiftSubst (monicMul monicPower double_precision twistHeight)
open TerminalNullFrame.LiftSubst.Theta

variable {M : PRAModel} {x : M.V}

def shiftedFrameEntry (a : FamilyNetwork 1) (b d D c u H k Cr r h j : PTm 1) :=
  let F := D*c
  let N := succ (succ F)
  let U := towerScalarUnit a d F u
  let V := towerScalarUnit a d F (ModularArithmetic.primePowerInverse a.p (d+d) u)
  let f := fieldSequence a.p c N
  let R := towerRelation a d F N f D U
  let X := towerParameter a d F N f D c zero U
  let q := pw a.p (d+d)
  let Z := monicMul q F R zero (degreeFactor q F R zero X V D d) (frameEntry a b d D c u H k Cr r h j)
  monicMul q F R zero (monicPower q F R zero X (twistHeight D)) Z

theorem projected_of_functional (a : FamilyNetwork 1) (b d D c u H k Cr r h t z : PTm 1)
    (L G : PTm 2) (hp : prime a.p ∈ theory M x) (hd : le one d ∈ theory M x)
    (hF : le one (D*c) ∈ theory M x) (ht : le one t ∈ theory M x)
    (unit : neg (dvd a.p t) ∈ theory M x)
    (lin : linearFunctionalModP L (pw a.p (d+d)) (D*c) z ∈ theory M x) :
    let q := pw a.p (d+d)
    let P := natCode (pw a.p d)
    (∀ j : PTm 1, degreeWord d (volume a.Q b a.m) j d ∈ theory M x →
      let Y := shiftedFrameEntry a b d D c u H k Cr r h j
      let y := inst2 G j (var 0)
      agreesAt a.p (d+d) (multiply P (multiply (multiply P y) (natCode t)))
        (natCode (rem (inst2 L Y z) q)) ∈ theory M x) →
    projectedWords (theory M x) a b d D c u H k Cr r h G := by
  intro q P rows
  let F := D*c
  let N := succ (succ F)
  let f := fieldSequence a.p c N
  let R := towerRelation a d F N f D (towerScalarUnit a d F u)
  have last := ipra_fact [hF] => Common.pred_lt (Common.pos_of_one_le hF)
  refine ⟨functionalWeight L q F R zero z,pred F,t,last,ht,unit,?_⟩
  intro j word
  ipra_derive [hp,hd,hF,lin,row := rows j word]
  have hq := (double_precision a.p d hp hd).andE₁
  have hR : _ ⊢[PRAAx] lt R (pw q F) :=
    generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  exact agree_congr (.eqRefl _) (natCode_congr
    (top_functional L q F R zero z _ hq hF hR lin).eqSymm) row

#print axioms projected_of_functional

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
