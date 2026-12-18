import IPRADerivations.Algebra.DividedPowers.TowerTableQuotient
import IPRADerivations.Algebra.DividedPowers.OrdinaryUnitCriterion
import IPRADerivations.Algebra.FiniteSeries.TowerUnitLiftUnit

/-! # Units of the series ring over a ramified tower packet

For the tower packet `𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − p·u)` with a scalar unit `u`
and the residue field `k = (ℤ/p)[y]/(f₀)`: a truncated series over `𝒜′` whose
constant term has an invertible image in the residue field is a unit of the
series ring (`tower_jet_unit`).

The constant term is a unit of `𝒜′` by `tower_unit_lift`, and
`jet_unit_of_constant_inverse` does the rest. The exponents `k` and `D` are
terms. `tower_jet_unit_of_inverse` is the statement for any unit `U₀` of the
relation with a given inverse in `𝒜′` (`tower_unit_lift_unit`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing (towerTableContext)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- `2 ≤ p^k` for `2 ≤ p` and `1 ≤ k`. -/
theorem two_le_prime_power (p k : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le two (pw p k) :=
  le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp)
    (pw_le_pw_exp (le_trans Common.one_le_two hp) hk)

/-- A series over the tower packet whose constant term is invertible in the residue field is a
unit. -/
theorem tower_jet_unit (p k F N A D E a S T u v S₂ L Z w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one) (hL : Γ ⊢[PRAAx] le one L)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) (entry Z zero) x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T) :
    IsUnit (ofJet (towerTableContext p (pw p k) F N A D S
      (coeffScale (pw p k) F u (basis (pw p k) F zero)) L (two_le_prime_power p k hp hk) hF) Z) := by
  have inv := tower_unit_lift p k F N A D E a S T u v S₂ (entry Z zero) w
    hp hk hF hFD size ha hIE haN lead high huv resid
  exact jet_unit_of_constant_inverse _ Z _ hL
    ((coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two (two_le_prime_power p k hp hk))
      (le_trans Common.one_le_two hF)).eqTrans inv)

/-- The same for any unit `U₀` of the relation with a given inverse `V` in the tower packet. -/
theorem tower_jet_unit_of_inverse (p k F N A D E a S T U0 V S₂ L Z w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) (entry Z zero) x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T)
    (hL : Γ ⊢[PRAAx] le one L) :
    IsUnit (ofJet (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF)
      Z) := by
  have e := tower_unit_lift_unit p k F N A D E a S T U0 V S₂ (entry Z zero) w
    hp hk hF hFD size ha hIE haN lead high inv resid
  exact jet_unit_of_constant_inverse _ Z _ hL
    ((coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two (two_le_prime_power p k hp hk))
      (le_trans Common.one_le_two hF)).eqTrans e)

#print axioms tower_jet_unit
#print axioms tower_jet_unit_of_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
