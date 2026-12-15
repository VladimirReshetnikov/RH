import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridDescent
import IPRADerivations.Algebra.FiniteSeries.ResidualRescale
import IPRADerivations.Algebra.FiniteSeries.CopyConstant
import IPRADerivations.Algebra.FiniteSeries.MatrixRescale

/-! # Recover the powered grid from the unscaled curve on every row

Pull back the prescribed residual table by the inverse scale.
Each of the five rows in each copy has multiplicity five. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridResidual (v : FamilyNetwork n) (b d S s t A : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let R := weightedRoot q p u
  let x := quarticData q p D s t u
  let w := inst2 quarticEmbedding (septicThreeInverse k D R S) x
  let C := integralWordTable p k F T t X d L A
  wordPreimage q F T t d L w (wordTable d L q F C)

theorem three_grid_rows (v : FamilyNetwork n) (b d S s t A : PTm n)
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
    let Z := quarticFifth q p D k s t
    let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
    let R := weightedRoot q p u
    let x := quarticData q p D s t u
    let a := inst2 quarticEmbedding (septicThreeFourth q D R S (primePowerInverse p k (num 32)) k) x
    let r := H*(one*one)
    let W := fourierWeights H b z.m r
    let U := threeGridResidual v b d S s t A
    let V := tripleData q F T t d L (threeGridCurve k S s t d) (formData q F T t d L M)
    let Y := residualProduct (evalFormBody matrixRowBody) q F T t p d L U ((b*z.m)*H) W V
    Γ ⊢[PRAAx] wordRescale q F T t d L a Y ≐ threeGridPowerTable v b d s t A r := by
  intro p H k q D F z L K u T Z M R x a r W U V Y
  let X := quarticParameter q p D s t u
  let C := integralWordTable p k F T t X d L A
  have hk := le_trans hd (le_add_left d d)
  obtain ⟨hq,hF,hT,_⟩ := three_trace_inputs k s t hk
  have curve := three_grid_curve k S s t d hk
  exact rescale_residual_forms matrixRowBody q F T t p d L a _ ((b*z.m)*H) W
    (formData q F T t d L M) (threeGridCurve k S s t d) _ C r hq hF hT
    (copy_constant_weights H (b*z.m) r) (matrix_body_forms _ _ _ _ _ _ _ _) curve.andE₁ curve.andE₂

#print axioms three_grid_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
