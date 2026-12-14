import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSepticTests
import IPRADerivations.Algebra.FiniteSeries.NumeralSeparation

/-! # The three ramified tests at seven for every positive truncation

Use the scalar 3, which has order 6 modulo 7. The curve,
correction, signed speed and seed are now determined terms.
There are no curve, symmetry or residue assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open BertrandCertificate (prime_7)
open ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (not_dvd_num num_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_seven_tests (d S : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 7
    let k := d+d
    let q := pw p k
    let j := primePowerInverse p k one
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let z := ramifiedAction q D I R S (L one)
    let V := scalarVector q D (pred q) (monicMul q D R S (L one) (L one))
    let X := MonicBasis.basis q D one
    let ρ := generatorPower q D R S I
    let a := ramifiedSepticCoefficient k D R S ρ
    let H := septicWeight q D R S ρ
    let h := coeffMul q D R S ρ H
    Γ ⊢[PRAAx] parameterPacket q p D I R S (L u) V ⋏
      monicMul q D R S z z ≐ scalarVector q D (pred q) (L p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p k D R S d one (primeLift p k D R S (num 3)) (inverseWeight p (num 3))
        (curveSeries p k D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h H := by
  intro p k q j I D u R L z V X ρ a H h
  have hw : Γ ⊢[PRAAx] neg (dvd p (num 3)) :=
    .impI (not_dvd_num 3 7 (by decide) (by decide) (.eqRefl _) .hyp0)
  refine ramified_septic_tests d S (num 3) hd hw ?_
  have hp : Γ ⊢[PRAAx] prime p := prime_7
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans (le_trans Common.one_le_two hp.andE₁) (le_base_pw hk)
  have period : Γ ⊢[PRAAx] I ≐ pred p := by
    ipra_lc natEq (Common.pos_of_two_le hp.andE₁) - natEq (eq_add_of_le (le_trans Common.one_le_two hp.andE₁))
  have hI : Γ ⊢[PRAAx] le one I :=
    le_congr (.eqRefl _) (period.eqTrans (pred_succ (num 6))).eqSymm (num_le (a := 1) (by decide))
  have hD := le_trans hI (le_add_right I I)
  exact prime_lift_three_seven k D R S hk hD (weighted_root_lt q p D u hq hD)

#print axioms ramified_seven_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
