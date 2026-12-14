import IPRADerivations.Algebra.DividedPowers.QuadraticMap
import IPRADerivations.Algebra.DividedPowers.TableQuadratic
import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate

/-! # Read the degree-two certificate directly in three coefficient rows

The parameter a and the speed ω are represented by constant
derivative tables. Proving their relations, and the nine short
coefficient equations, suffices at any precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap

variable [ModularCoefficients] (c : TableContext Γ)

theorem quadratic_certificate (a b z A B C : PTm n) (i : Carrier c)
    (hi : i ^ 2 = -1)
    (rows :
      let t Y := ofTable c (jetConst c.q c.F c.N Y)
      let ω := t z
      let r P j := t (entry P j)
      ω ^ 2 = ω - 2 ∧ (t a) ^ 2 = -3 * i * (2 * ω - 1) ∧
      r A zero = 0 ∧ r A one = ω - 2 ∧ r A two = i * (ω + 1) ∧
      r B zero = 1 ∧ r B one = -2 * i * ω ∧ r B two = 2 - ω ∧
      r C zero = ω ∧ r C one = i * (3 - ω) ∧ r C two = ω) :
    curvePolynomialCertificate c a b z one A B C := by
  let ω := ofTable c (jetConst c.q c.F c.N z)
  let e := ofTable c (jetConst c.q c.F c.N a)
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := ofTable c (sequence readX (succ c.N) H)
  obtain ⟨hw, ha, A₀, A₁, A₂, B₀, B₁, B₂, C₀, C₁, C₂⟩ := rows
  unfold curvePolynomialCertificate
  dsimp only
  simp only [show succ (one : PTm n) = two from rfl, of_table_quadratic,
    of_table_quadratic_derivative, of_table_const_long c _ a (le_succ_self _),
    A₀, A₁, A₂, B₀, B₁, B₂, C₀, C₁, C₂, _root_.zero_add]
  exact ⟨quadratic_X i ω x hi hw, quadratic_V e i ω x hi hw ha⟩

#print axioms quadratic_certificate

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
