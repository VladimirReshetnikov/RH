import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicGridLift

/-! # An explicit rational coefficient for the five-row product at three

Compute in the rational cyclic algebra first and take the normalized
trace once, after multiplying all the rows. Neither the extension
parameters nor an assumed rational witness enter the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridVector (v : FamilyNetwork n) (b d i : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let z := threeNetwork v
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  entry (coordinateFourierGrid H d (volume z.Q b z.m) z.Q K (frameInverse p H one)
    (b*z.m) Y) i

def threeGridCoefficient (v : FamilyNetwork n) (b d i : PTm n) :=
  rationalTrace (threeGridVector v b d i) (num 4)

theorem three_grid_vector (v : FamilyNetwork n) (b d i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d (volume (threeNetwork v).Q b (threeNetwork v).m))) :
    let p : PTm n := num 3
    let H : PTm n := num 5
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let j := quo i (LeanProofs.IPRA.Algebra.FiniteSeries.wordBlock d L)
    Γ ⊢[PRAAx] clearedTable p (d+d) (pw p j) H (threeGridVector v b d i) (threeGridPacket v b d i) := by
  intro p H z L j
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk := le_trans hd (le_add_left d d)
  have hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  have hm := num_le (Γ := Γ) (a := 2) (b := 5) (by decide)
  have fit : Γ ⊢[PRAAx] le L (z.Q*(b*z.m)) :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  let K := TerminalVacuumCyclotomicPrimitiveLabels.labels H
  let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
  exact cleared_words_at (cyclic_grid_lift p (d+d) H d L z.Q K (frameInverse p H one)
    (b*z.m) Y hp hq hm fit (three_grid_prefix (d+d) d)) hi

theorem three_grid_rational_entry (v : FamilyNetwork n) (b d s t i : PTm n)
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
    Γ ⊢[PRAAx] scaledEntry p k F T t X j (threeGridCoefficient v b d i)
      (entry (matrixProduct q F T t d L ((b*z.m)*H) M A) i) := by
  exact three_grid_trace v b d s t i (threeGridVector v b d i) hd hi (three_grid_vector v b d i hd hi)

#print axioms three_grid_vector
#print axioms three_grid_rational_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
