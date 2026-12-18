import IPRADerivations.Algebra.DividedPowers.TableInternalPower
import IPRADerivations.Algebra.DividedPowers.TableEvaluationMap
import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.ThetaModulusReduction

/-! # The internal power of tables commutes with the maps of table rings

`tablePow`, the power of a class of divided-power tables with a term exponent,
commutes with

* restriction to a shorter length (`restrict_tablePow`);
* the map induced by a coefficient homomorphism (`coefficientMap_tablePow`);
* in particular reduction of the modulus (`reductionMap_tablePow`).

The class of a power does not depend on the length used to compute it
(`of_table_power_long`), and a coefficient homomorphism maps the power program
to the power program (`jet_map_table_power`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Restriction to a shorter length commutes with the internal power. -/
theorem restrict_tablePow (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (A : Carrier c) (j : PTm n) :
    restrict c i hi (tablePow c A j) = tablePow (atLength c i) (restrict c i hi A) j := by
  induction A using table_ind c with
  | _ T => exact of_table_power_long (atLength c i) c.N T j hi

/-- The map induced by a coefficient homomorphism commutes with the internal power. -/
theorem coefficientMap_tablePow (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (len : Γ ⊢[PRAAx] le b.N c.N) (A : Carrier c) (j : PTm n) :
    coefficientMap c b f x hom len (tablePow c A j) =
      tablePow b (coefficientMap c b f x hom len A) j := by
  induction A using table_ind c with
  | _ T =>
    exact (of_table_congr b (jet_map_table_power f c.q c.F c.R c.S b.q b.F b.R b.S x c.N T j
      (table_modulus_pos c) (table_modulus_pos b) hom)).trans
      (of_table_power_long b c.N _ j len)

#print axioms restrict_tablePow
#print axioms coefficientMap_tablePow

section Monic

open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open CoordinateCoefficients PackedMonicCoefficients

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- Reduction of the modulus commutes with the internal power. -/
theorem reductionMap_tablePow (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (A : Carrier c) (j : PTm n) :
    reductionMap c Q T i hQ dv hi (tablePow c A j) =
      tablePow (reducedContext c Q T i hQ) (reductionMap c Q T i hQ dv hi A) j :=
  coefficientMap_tablePow c (reducedContext c Q T i hQ) _ _ _ hi A j

#print axioms reductionMap_tablePow

end Monic

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
