import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedPrimeTangent
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # Prime tangent calibration in the ring of divided powers

Use the constant table of the explicit packet quotient as the
witness for the prime coefficient in the theta comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open Primes (prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_prime_calibration (p d D R S U V a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (live : Γ ⊢[PRAAx] le p d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a) :
    let q := pw p (d+d)
    let dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
    let c : TableContext Γ := ⟨q, D, R, S, d, packet.andE₂.andE₁,
      le_trans Common.one_le_two dim.andE₁, dim.andE₂.andE₁⟩
    let H := curveHistory q D R S a (coeffZero q D) d
    let ρ := generatorPower q D R S (pred p)
    ∃ Z : Carrier c, constantTable c ρ * constantTable c (inst2 readY p H) =
      -tableScalar c p + tableScalar c p * constantTable c ρ * Z := by
  intro q dim c H ρ
  let u := coeffUnit q D R S
  let y := inst2 readY p H
  let Z := parameterQuotient q p D (pred p) R S V
    (quotientVector p D (monicMul q D R S ρ y)) (coeffScale q D (pred q) u)
  have h : Γ ⊢[PRAAx] coeffMul q D R S ρ y ≐ coeffScale q D p
      (coeffAdd q D (coeffScale q D (pred q) u) (coeffMul q D R S ρ Z)) :=
    ramified_prime_tangent p d D R S U V a hp live packet dil
  have sign : constantTable c (coeffScale q D (pred q) u) = -1 :=
    (of_table_const_neg c u).trans (congrArg Neg.neg (constant_table_one c))
  refine ⟨constantTable c Z, ?_⟩
  rw [← constant_table_mul, constant_table_congr c h, constant_table_scale,
    constant_table_add, sign, constant_table_mul]
  ring

#print axioms ramified_prime_calibration

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
