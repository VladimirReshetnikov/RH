import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridLift
import IPRADerivations.Algebra.FiniteSeries.CoordinateTraceTable

/-! # A rational word table for the whole period-five product at three

The table is independent of both auxiliary extension parameters.
The support mask allows the same table to be used in convolutions. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree subst_inertDegree)
open ModularArithmetic (primePowerInverse frameInverse subst_frameInverse subst_primePowerInverse)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series subst_series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridTable (v : FamilyNetwork n) (b d : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  maskedTraceTable (num 4) d L (coordinateFourierGrid H d L z.Q (ReducedResidues.labels H)
    (frameInverse p H one) (b*z.m) Y)

theorem three_grid_rational_words (v : FamilyNetwork n) (b d s t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let K := ReducedResidues.labels H
    let u := pred q * primePowerInverse p k two
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    let Z := quarticFifth q p D k s t
    let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let A := scaledRationalSeries p k F T t X d Y
    Γ ⊢[PRAAx] scaledWords p k F T t X d L (threeGridTable v b d)
      (matrixProduct q F T t d L ((b*z.m)*H) M A) := by
  dsimp only [scaledWords,threeGridTable,threeNetwork,cyclotomicNetwork]
  ipra_enter [hi] with [hd] using [subst_wordLength,subst_scaledWordAt,subst_entry,
    subst_maskedTraceTable,subst_coordinateFourierGrid,subst_matrixProduct,subst_scaledRationalSeries,
    subst_fourierForms,subst_quarticFifth,subst_quarticRelation,subst_quarticParameter,
    subst_frameInverse,subst_inertDegree,subst_primePowerInverse,subst_volume,ReducedResidues.subst_labels,
    Totient.phi,subst_series,subst_integerTheta,subst_septicLinear,pw,num]
  ipra_scope i sh Δ shifting [b,d,s,t]
  exact scaled_trace_word (prime_num 3 1 (by decide) (by decide) (by decide)) hi
    (matrix_product_support _ _ _ _ _ _ _ _ _)
    (three_grid_rational_entry (ReplayLinear.extend v) b' d' s' t' i hd hi)

#print axioms three_grid_rational_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
