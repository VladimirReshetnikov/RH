import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocalLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalarTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorHalving
import IPRADerivations.Algebra.FiniteSeries.PrimitiveScalarLift

/-! # A local ramified logarithm from the curve action

When the horizontal correction is free, choose its residue by
dividing the selected horizontal derivative by four. The resulting
logarithm is for this choice of correction. Reading a prescribed
rational row still needs the comparison at that row. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Coefficients
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse primitiveSeed quarterVector four_times_quarter)
open Primes (prime)

variable {n : ℕ}

def ramifiedQuarter (p d D R S a : PTm n) :=
  let q := pw p (d+d)
  let H := curveHistory q D R S a (coeffZero q D) d
  quarterVector p (pred p) (inst2 readX (pred p) H)
ipra_subst ramifiedQuarter [ModularArithmetic.subst_quarterVector,subst_inst2,subst_curveHistory,
  subst_coeffZero,pw]

theorem ramified_quarter_read {Γ : List (Fm PTm n)} (p d D R S a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a (ramifiedQuarter p d D R S a) :=
  .impI (four_times_quarter p (pred p) _ (le_trans Common.one_le_two hp.andE₁) odd).eqSymm.wk

theorem ramified_sample {M : PRAModel} {x : M.V} (p d δ a b f : PTm 1)
    (hp : prime p ∈ theory M x) (odd : (rem p two ≐ one) ∈ theory M x)
    (hd : le one d ∈ theory M x) (hb : neg (dvd p b) ∈ theory M x) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R zero
    let z := ramifiedAction q D I R zero (L b)
    let V := scalarVector q D (pred q) (monicMul q D R zero (L b) (L b))
    let A := ramifiedQuarter p d D R zero a
    let h := monicMul q D R zero (generatorPower q D R zero I) A
    scalarCurveAction p (d+d) D I R zero d a z b f ∈ theory M x →
    localLog .ramified (theory M x) p d δ u a h V A (primitiveSeed p) := by
  intro q j I D u R L z V A h action
  have seed : (neg (dvd p (primitiveSeed p)) ⋏ primitiveResidue p (d+d) D R zero
      (primeLift p (d+d) D R zero (primitiveSeed p)) (pred (pw p one))) ∈ theory M x := by
    ipra_derive [hp,hd,odd]
    have width := PhiLower.two_le_odd_prime_sub_one hp odd
    have hD := le_trans Common.one_le_two (le_trans width (le_add_right I I))
    have hk := le_trans hd (le_add_right d d)
    have hq := le_trans hp.andE₁ (le_base_pw hk)
    have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
    exact primitive_scalar_lift p (d+d) D R zero hp hk hD hR
  obtain ⟨hw,gen⟩ := mem_and_iff.mp seed
  have tests := ipra_fact [hp,hd,hb,odd,hw,gen,action] =>
    ramified_scalar_tests p d zero a b f (primitiveSeed p) h A hp hd hb odd hw
      (.andI gen (.andI action (.andI (.eqRefl h) (ramified_quarter_read p d D R zero a hp odd))))
  simp only [mem_and_iff] at tests
  exact ⟨tests.1,hw,tests.2.2.2.1,tests.2.2.2.2⟩

#print axioms ramified_quarter_read
#print axioms ramified_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
