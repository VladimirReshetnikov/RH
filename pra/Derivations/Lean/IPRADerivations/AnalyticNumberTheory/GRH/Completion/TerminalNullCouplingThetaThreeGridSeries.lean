import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeFixedSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeNetwork
import IPRADerivations.Algebra.FiniteSeries.MatrixRescale
import IPRADerivations.Algebra.FiniteSeries.RationalTraceEntry

/-! # The fixed rational series on the five-row network at three

Use the labels, scale and copy count of the network. At any word
address the extension parameter contributes only its power indexed
by total degree. The scalar is computed in the cyclic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num not_dvd_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridPacket (v : FamilyNetwork n) (b d i : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let z := threeNetwork v
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  let q := pw p (d+d)
  entry (cyclicGrid scaledRationalBody q d (volume z.Q b z.m) z.Q H K (frameInverse p H one)
    (b*z.m) (pairT (pairT p (d+d)) Y)) i

def threeGridRead (v : FamilyNetwork n) (b d i : PTm n) :=
  let p : PTm n := num 3
  let k := d+d
  traceScalar (pw p k) (num 4) (primePowerInverse p k (num 4)) (threeGridPacket v b d i)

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

/-- It suffices to lift the five coordinates of the cyclic product.
The trace division by four costs no additional power of three. -/
theorem three_grid_trace (v : FamilyNetwork n) (b d s t i B : PTm n)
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
    let j := quo i (LeanProofs.IPRA.Algebra.FiniteSeries.wordBlock d L)
    (Γ ⊢[PRAAx] clearedTable p k (pw p j) H B (threeGridPacket v b d i)) →
    (Γ ⊢[PRAAx] scaledEntry p k F T t X j (rationalTrace B (num 4))
      (entry (matrixProduct q F T t d L ((b*z.m)*H) M A) i)) := by
  intro p H k q D F z L K u T X Z M Y A j h
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk := le_trans hd (le_add_left d d)
  obtain ⟨hq,_hF,_hT,_hm,_hz,inv⟩ := three_trace_inputs k s t hk
  have unit : Γ ⊢[PRAAx] neg (dvd p (num 4)) :=
    .impI (not_dvd_num 4 3 (by decide) (by decide) (.eqRefl _) .hyp0)
  have e := (Division.div_mod_of_lt (Common.pos_of_two_le hq) hq).andE₂
  exact scaled_entry_trace p k F T t X j (num 4) (primePowerInverse p k (num 4)) B
    (threeGridPacket v b d i) _ hp (num_le (a := 1) (b := 4) (by decide)) unit
    (inv.eqTrans e.eqSymm) h (three_grid_series v b d s t i hd hi)

#print axioms three_grid_series
#print axioms three_grid_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
