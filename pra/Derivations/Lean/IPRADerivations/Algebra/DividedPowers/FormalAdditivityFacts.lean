import IPRADerivations.Algebra.DividedPowers.IndeterminateFactor
import IPRADerivations.Algebra.DividedPowers.EulerNearStep
import IPRADerivations.Algebra.DividedPowers.OrdinaryAddition
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse
import IPRADerivations.Algebra.DividedPowers.OrdinaryMultipleVelocity
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Jet-ring facts for the additivity of the point iteration

In the jet ring of a table context:

* `cleared_addX`, `cleared_addY`: the explicit sum `addX`, `addY` satisfies the
  cleared relations `L² X = numX`, `L³ Y = numY` of `EulerIdentity`, with
  `L = 1 − x z`, when the first point has no constant term.
* `one_sub_indeterminate_unit`: `1 − T s` is a unit for every `s`.
* `two_unit`: `2` is a unit when the modulus is `2h + 1`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem cleared_addX (a x y z w : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) :
    Euler.den (ofJet c x) (ofJet c z) ^ 2 * ofJet c (addX c.q c.F c.R c.S c.N a x y z w) =
      Euler.numX (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
  have hI := inverse_product c x z hn hx
  have e : ∀ D I M : Jet c, I * D = 1 → D ^ 2 * (I ^ 2 * M) = M := fun D I M h => by
    linear_combination M * (I * D + 1) * h
  rw [of_jet_addX]
  exact e _ _ _ hI

theorem cleared_addY (a x y z w : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) :
    Euler.den (ofJet c x) (ofJet c z) ^ 3 * ofJet c (addY c.q c.F c.R c.S c.N a x y z w) =
      Euler.numY (ofJet c (jetConst c.q c.F c.N a)) (ofJet c x) (ofJet c y) (ofJet c z) (ofJet c w) := by
  have hI := inverse_product c x z hn hx
  have e : ∀ D I M : Jet c, I * D = 1 → D ^ 3 * (I ^ 3 * M) = M := fun D I M h => by
    linear_combination M * (I ^ 2 * D ^ 2 + I * D + 1) * h
  rw [of_jet_addY]
  exact e _ _ _ hI

theorem indeterminate_initial (hn : Γ ⊢[PRAAx] le one c.N) :
    Γ ⊢[PRAAx] entry (indeterminateJet c.q c.F c.R c.S c.N) zero ≐ coeffZero c.q c.F :=
  jet_monomial_miss _ _ _ _ _ _ hn (.impI (succ_ne_zero (a := zero) Prf.hyp0))

theorem one_sub_indeterminate_unit (hn : Γ ⊢[PRAAx] le one c.N) (s : Jet c) :
    IsUnit (1 - ofJet c (indeterminateJet c.q c.F c.R c.S c.N) * s) := by
  refine jet_ind c (motive := fun s => IsUnit (1 - ofJet c (indeterminateJet c.q c.F c.R c.S c.N) * s))
    (fun S => ?_) s
  have hI := inverse_product c _ S hn (indeterminate_initial c hn)
  exact IsUnit.of_mul_eq_one _ ((_root_.mul_comm _ _).trans hI)

theorem two_unit (h : PTm n) (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h)) : IsUnit (2 : Jet c) := by
  have pos := le_trans Common.one_le_two c.hq
  have prod : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffScalar c.q c.F c.R c.S (succ h))
      (coeffScalar c.q c.F c.R c.S two) ≐ coeffUnit c.q c.F c.R c.S := by
    refine (coeff_scalar_mul _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
    have e : Γ ⊢[PRAAx] succ h * two ≐ succ c.q := by
      refine Prf.eqTrans ?_ (congrSucc hq).eqSymm
      apply deriveNat; ipra_simps; ring
    have hM : Γ ⊢[PRAAx] c.q ≐ succ (pred c.q) := Common.pos_of_one_le pos
    have small := LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_small c.hq c.hq
    have shift : Γ ⊢[PRAAx] rem (succ c.q) c.q ≐ rem one c.q :=
      (congrAp2 remF (show Γ ⊢[PRAAx] succ c.q ≐ c.q * one + one by ipra_ring) (.eqRefl _)).eqTrans
        (LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_add_mul hM one one)
    refine (coeff_scalar_congr _ _ _ _ _ _ pos ((congrAp2 remF e (.eqRefl _)).eqTrans shift)).eqTrans
      (coeff_scalar_of_one _ _ _ _ _ c.hq c.hF c.hR small)
  have s2 : scalarJet c two = 2 := by
    rw [show (two : PTm n) = succ one from rfl, scalar_jet_succ, scalar_jet_one]; norm_num
  have k := (constant_product c _ _).symm.trans (constant_congr c prod)
  have one' : constant c (coeffUnit c.q c.F c.R c.S) = 1 := rfl
  rw [one'] at k
  unfold scalarJet at s2
  rw [s2] at k
  exact IsUnit.of_mul_eq_one _ ((_root_.mul_comm _ _).trans k)

#print axioms cleared_addX
#print axioms one_sub_indeterminate_unit
#print axioms two_unit

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
