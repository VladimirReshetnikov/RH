import IPRADerivations.Algebra.DividedPowers.TowerTableUnit
import IPRADerivations.Algebra.FiniteSeries.TowerParameterUnit

/-! # Units over a ramified tower packet, from residues in the field only

For the tower packet `𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀)` and the residue field
`k = (ℤ/p)[y]/(f₀)`: if the residue of `U₀` in `k` is invertible, then a
divided-power table or a truncated series over `𝒜′` whose constant term has an
invertible residue in `k` is a unit of its ring
(`TableRing.tower_table_unit_of_residues`,
`OrdinaryRing.tower_jet_unit_of_residues`).

No inverse of `U₀` in `𝒜′` is assumed: `tower_parameter_unit` constructs it
from the inverse of the residue, and `tower_table_unit_of_inverse`,
`tower_jet_unit_of_inverse` do the rest. The exponents `k` and `D` and the
length are terms. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing (two_le_prime_power)

/-- A divided-power table over the tower packet is a unit as soon as the residues in the field of
`U₀` and of its constant term are invertible. -/
theorem tower_table_unit_of_residues (p k F N A D E a S T U0 S₂ L Z w w0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (unit :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) (entry Z zero) x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T) :
    IsUnit (ofTable (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk)
      hF) Z) :=
  tower_table_unit_of_inverse p k F N A D E a S T U0 _ S₂ L Z w hp hk hF hFD size ha hIE haN
    lead high
    (tower_parameter_unit p k F N A D E a S T U0 S₂ w0 hp hk hF hFD size ha hIE haN lead high unit)
    resid

#print axioms tower_table_unit_of_residues

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing (towerTableContext)

/-- A truncated series over the tower packet is a unit as soon as the residues in the field of
`U₀` and of its constant term are invertible. -/
theorem tower_jet_unit_of_residues (p k F N A D E a S T U0 S₂ L Z w w0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (ha : Γ ⊢[PRAAx] le two a) (hIE : Γ ⊢[PRAAx] one + E ≐ D)
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (unit :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) U0 x)
          (inst2 (composeBody projectBody packedEvalBody) w0 x) ≐ coeffUnit p a r T)
    (resid :
      let r := generatorRelation p a (substitutionVector p a N A one (coeffZero p a))
      let x := pairT (pairT p F) (packedEvalData p a r T (basis p a one) F)
      Γ ⊢[PRAAx] coeffMul p a r T (inst2 (composeBody projectBody packedEvalBody) (entry Z zero) x)
          (inst2 (composeBody projectBody packedEvalBody) w x) ≐ coeffUnit p a r T)
    (hL : Γ ⊢[PRAAx] le one L) :
    IsUnit (ofJet (towerTableContext p (pw p k) F N A D S U0 L (two_le_prime_power p k hp hk) hF)
      Z) :=
  tower_jet_unit_of_inverse p k F N A D E a S T U0 _ S₂ L Z w hp hk hF hFD size ha hIE haN
    lead high
    (tower_parameter_unit p k F N A D E a S T U0 S₂ w0 hp hk hF hFD size ha hIE haN lead high unit)
    resid hL

#print axioms tower_jet_unit_of_residues

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
