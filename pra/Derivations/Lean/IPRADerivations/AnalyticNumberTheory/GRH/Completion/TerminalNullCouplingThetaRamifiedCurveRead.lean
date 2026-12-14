import IPRADerivations.Algebra.DividedPowers.CurvePrimeTheta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketCancelTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedPrimeCalibration

/-! # The horizontal row from a ramified theta certificate

The comparison uses the prime row only when p < d. The hypotheses
on the local map are therefore imposed in that extended context.
Projecting the result of the prime-row calculation removes the
multiple of the parameter after one cancellation of p. The
calibration of the tangent follows from the packet and dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure RamifiedThetaData (c : TableContext Γ) (a p ρ α m P e A : PTm n) : Prop where
  initial : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S
  square : constantTable c α ^ 2 = -tableScalar c p
  factor : ∃ M : Carrier c, constantTable c α = constantTable c ρ * M
  correction : constantTable c e = -(4 * constantTable c ρ * constantTable c A)
  test : curveThetaTest c a (coeffZero c.q c.F) α p m P (constantTable c e)
  derivative :
    let H := curveHistory c.q c.F c.R c.S a (coeffZero c.q c.F) c.N
    let x := Foundations.MasterCertificate.sequence readX (succ c.N) H
    let dP := polyDerivative c.q c.F (succ (succ m)) P
    let B := evalTable c.q c.F c.R c.S (succ m) (succ c.N) x dP
    ∃ U : Carrier c, ofTable c B = constantTable c ρ * U

theorem ramified_curve_read_at (p d D R S U V a A α m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (data : let q := pw p (d+d)
      let c := packetTableContext q p D (pred p) R S U V d packet
      RamifiedThetaData c a p (generatorPower q D R S (pred p)) α m P e A) :
    let q := pw p (d+d)
    let I := pred p
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] scalarVector p I one (inst2 readX I H) ≐ scalarVector p I two (scalarVector p I two A) := by
  intro q I H
  let c := packetTableContext q p D I R S U V d packet
  let X := inst2 readX I H
  let Y := coeffScale c.q c.F two (coeffScale c.q c.F two A)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hd := le_trans hp.andE₁ (le_of_lt hi)
  have hq := table_modulus_pos c
  have hdiv := packet.andE₂.andE₂.andE₁
  have hI := packet.andE₂.andE₂.andE₂.andE₂.andE₁
  have cal := ramified_prime_calibration p d D R S U V a hp (le_of_lt hi) packet dil
  have compare := curve_prime_theta c a p _ α m P e A hp hi data.initial data.square
    data.factor data.correction data.test data.derivative cal
  have hY : constantTable c Y = 4 * constantTable c A := by
    unfold Y
    rw [constant_table_two, constant_table_two]
    ring
  rw [← hY] at compare
  refine (packet_cancel_table p (d+d) D I R S U V d X Y hp (le_trans hd (le_add_right d d))
    (le_trans Common.one_le_two hd) packet compare).eqTrans ?_
  refine (project_scale p q D I two (scalarVector q D two A) pos hq hdiv hI).eqTrans ?_
  refine scalar_right_congr _ _ _ ((project_scale _ _ _ _ _ _ pos hq hdiv hI).eqTrans ?_)
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]

theorem ramified_curve_read (p d D R S U V a A α m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (data : let q := pw p (d+d)
      let c := packetTableContext q p D (pred p) R S U V d (packet.wk (ψ := lt p d))
      RamifiedThetaData c a p (generatorPower q D R S (pred p)) α m P e A) :
    Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a A :=
  .impI (ramified_curve_read_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp.wk Prf.hyp0 packet.wk dil.wk data)

#print axioms ramified_curve_read_at
#print axioms ramified_curve_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
