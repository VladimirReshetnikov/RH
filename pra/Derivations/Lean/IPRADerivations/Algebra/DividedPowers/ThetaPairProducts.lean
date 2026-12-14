import IPRADerivations.Algebra.DividedPowers.CurveThetaMotion
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative

/-! # The two theta products in the addition formula

The factors at speeds r + s and r − s give L. The squared factors at r and s
give F. Their logarithmic derivatives differ by Q, an identity expressed
without division so it holds in every coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

abbrev thetaPairL (h k : PTm n) : PTm n :=
  tableMul c.q c.F c.R c.S (succ c.N) h k

abbrev thetaPairF (f g : PTm n) : PTm n :=
  let mul := tableMul c.q c.F c.R c.S (succ c.N)
  mul (mul f f) (mul g g)

theorem table_mul_initial_unit {A B : PTm n}
    (ha : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit c.q c.F c.R c.S)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S) :
    Γ ⊢[PRAAx] entry (tableMul c.q c.F c.R c.S (succ c.N) A B) zero ≐
      coeffUnit c.q c.F c.R c.S := by
  refine (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) (Common.one_le_succ _)).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ ha hb).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR)

variable [ModularCoefficients]

theorem slope_mul_log {A B : PTm n} {a b : Carrier c}
    (ha : slope c A = a * ofTable c A) (hb : slope c B = b * ofTable c B) :
    let P := tableMul c.q c.F c.R c.S (succ c.N) A B
    slope c P = (a + b) * ofTable c P := by
  dsimp only
  rw [slope_mul c _ _ _ (le_refl _), of_table_mul_long c _ _ _ (le_succ_self _), ha, hb]
  ring

theorem theta_pair_products {b x v f z u g X V h U W k : PTm n} {r s : Carrier c}
    (hf : thetaMotion c b x v f r) (hg : thetaMotion c b z u g s)
    (hh : thetaMotion c b X V h (r + s)) (hk : thetaMotion c b U W k (r - s))
    (if₀ : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S)
    (ig₀ : Γ ⊢[PRAAx] entry g zero ≐ coeffUnit c.q c.F c.R c.S)
    (ih₀ : Γ ⊢[PRAAx] entry h zero ≐ coeffUnit c.q c.F c.R c.S)
    (ik₀ : Γ ⊢[PRAAx] entry k zero ≐ coeffUnit c.q c.F c.R c.S) :
    let L := thetaPairL c h k
    let F := thetaPairF c f g
    let t := ofTable c
    let j := ofTable (atLength c (succ c.N))
    let g₀ := -(2 * r * t v + 2 * s * t u)
    let Q := (r + s) * t V + (r - s) * t W + g₀
    (Γ ⊢[PRAAx] entry L zero ≐ coeffUnit c.q c.F c.R c.S) ∧
    (Γ ⊢[PRAAx] entry F zero ≐ coeffUnit c.q c.F c.R c.S) ∧
    slope c L = (g₀ - Q) * t L ∧ slope c F = g₀ * t F ∧
    j L = j h * j k ∧ j F = j f ^ 2 * j g ^ 2 := by
  refine ⟨table_mul_initial_unit c ih₀ ik₀,
    table_mul_initial_unit c (table_mul_initial_unit c if₀ if₀) (table_mul_initial_unit c ig₀ ig₀),
    ?_, ?_, rfl, ?_⟩
  · refine (slope_mul_log c hh.2 hk.2).trans ?_
    congr 1
    ring
  · refine (slope_mul_log c (slope_mul_log c hf.2 hf.2) (slope_mul_log c hg.2 hg.2)).trans ?_
    congr 1
    ring
  · rw [sq, sq]
    rfl

#print axioms table_mul_initial_unit
#print axioms slope_mul_log
#print axioms theta_pair_products

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
