import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeNetwork
import IPRADerivations.Algebra.FiniteSeries.MatrixRescale

/-! # The fixed rational series on the five-row network at three

Use the labels, scale and copy count of the network. At any word
address the extension parameter contributes only its power indexed
by total degree. The scalar is computed in the cyclic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.PTm (num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridRead (v : FamilyNetwork n) (b d i : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let z := threeNetwork v
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  threeGridScalar scaledRationalBody (d+d) d (volume z.Q b z.m) z.Q K (frameInverse p H one)
    (b*z.m) (pairT (pairT p (d+d)) Y) i

theorem three_grid_series (v : FamilyNetwork n) (b d s t i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d (volume (threeNetwork v).Q b (threeNetwork v).m))) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let F := two*(two*D)
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
    let u := pred q * primePowerInverse p k two
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    let Z := quarticFifth q p D k s t
    let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let A := scaledRationalSeries p k F T t X d Y
    Γ ⊢[PRAAx] entry (matrixProduct q F T t d L ((b*z.m)*H) M A) i ≐
      scalarVector q F (threeGridRead v b d i) (monicPower q F T t X (quo i (LeanProofs.IPRA.Algebra.FiniteSeries.wordBlock d L))) := by
  intro p H k q D F z L K u T X Z M Y A
  have hk := le_trans hd (le_add_left d d)
  obtain ⟨hq,hF,hT,_hm,_hz,_inv⟩ := three_trace_inputs k s t hk
  have fit : Γ ⊢[PRAAx] le L (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  have result := matrix_rescale_scalar scaledRationalBody q F T t X d L ((b*z.m)*H) M
    (pairT (pairT p k) Y) i (threeGridRead v b d i) hq hF hT hi
    (three_grid_scalar scaledRationalBody k s t d L z.Q K (frameInverse p H one)
      (b*z.m) (pairT (pairT p k) Y) i hk fit hi)
  exact result

#print axioms three_grid_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
