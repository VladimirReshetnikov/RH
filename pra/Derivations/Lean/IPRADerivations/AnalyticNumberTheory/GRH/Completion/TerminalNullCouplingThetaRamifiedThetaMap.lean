import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCurveRead
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # A theta certificate for a prescribed correction

Use the signed square of the speed and h = ρA. The derivative
factor is automatic if the denominator can be written as 1+ρQ.
All polynomial identities are in the original table ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedThetaConstant (q D h : PTm n) :=
  coeffScale q D (pred q) (coeffScale q D two (coeffScale q D two h))
ipra_subst ramifiedThetaConstant [subst_coeffScale]

theorem ramified_theta_data (c : TableContext Γ) (p ρ α B a m P Q h A : PTm n)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S α α ≐
      coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F p (coeffUnit c.q c.F c.R c.S)))
    (speed : Γ ⊢[PRAAx] α ≐ coeffMul c.q c.F c.R c.S ρ B)
    (hh : Γ ⊢[PRAAx] h ≐ coeffMul c.q c.F c.R c.S ρ A)
    (initial : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (den : let N := succ (succ (succ m))
      Γ ⊢[PRAAx] P ≐ jetAdd c.q c.F N (jetUnit c.q c.F c.R c.S N)
        (jetAct c.q c.F c.R c.S N ρ Q))
    (test : curveThetaTest c a (coeffZero c.q c.F) α p m P (-(4 * constantTable c h))) :
    RamifiedThetaData c a p ρ α m P (ramifiedThetaConstant c.q c.F h) A := by
  have corr : constantTable c (ramifiedThetaConstant c.q c.F h) = -(4 * constantTable c h) := by
    refine (of_table_const_neg c _).trans ?_
    change -constantTable c (coeffScale c.q c.F two (coeffScale c.q c.F two h)) = _
    rw [constant_table_two, constant_table_two]
    ring
  refine ⟨initial, ?_, ⟨constantTable c B, ?_⟩, ?_, ?_, ?_⟩
  · rw [_root_.pow_two, ← constant_table_mul, constant_table_congr c sq]
    exact of_table_const_neg c _
  · exact (constant_table_congr c speed).trans (constant_table_mul c _ _)
  · rw [corr,constant_table_congr c hh,constant_table_mul,_root_.mul_assoc]
  · rw [corr]
    exact test
  · exact ⟨_,table_derivative_factor c _ (succ m) P ρ Q den⟩


theorem ramified_curve_read_of_theta (p d D R S U V a h A α B m P Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (sq : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q D R S α α ≐ coeffScale q D (pred q) (coeffScale q D p (coeffUnit q D R S)))
    (speed : let q := pw p (d+d)
      Γ ⊢[PRAAx] α ≐ coeffMul q D R S (generatorPower q D R S (pred p)) B)
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ coeffMul q D R S (generatorPower q D R S (pred p)) A)
    (initial : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) D R S)
    (den : let q := pw p (d+d)
      let N := succ (succ (succ m))
      Γ ⊢[PRAAx] P ≐ jetAdd q D N (jetUnit q D R S N)
        (jetAct q D R S N (generatorPower q D R S (pred p)) Q))
    (test : let q := pw p (d+d)
      let c := packetTableContext q p D (pred p) R S U V d (packet.wk (ψ := lt p d))
      curveThetaTest c a (coeffZero q D) α p m P (-(4 * constantTable c h))) :
    Γ ⊢[PRAAx] ramifiedCurveRead p d D R S a A := by
  let q := pw p (d+d)
  let c := packetTableContext q p D (pred p) R S U V d (packet.wk (ψ := lt p d))
  exact ramified_curve_read p d D R S U V a A α m P (ramifiedThetaConstant q D h) hp packet dil
    (ramified_theta_data c p _ α B a m P Q h A sq.wk speed.wk hh.wk initial.wk den.wk test)

#print axioms ramified_theta_data
#print axioms ramified_curve_read_of_theta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
