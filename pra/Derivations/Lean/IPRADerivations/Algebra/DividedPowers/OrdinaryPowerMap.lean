import IPRADerivations.Algebra.DividedPowers.OrdinaryPower
import IPRADerivations.Algebra.DividedPowers.OrdinaryRestriction
import IPRADerivations.Algebra.DividedPowers.OrdinaryReduction
import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.FiniteSeries.EvaluationLength
import IPRADerivations.Algebra.FiniteSeries.JetMap

/-! # The internal power of series commutes with the maps of series rings

`jetPow`, the power of a class of ordinary truncated series with a term
exponent, commutes with

* restriction to a shorter length (`restrictJet_jetPow`);
* the map induced by a coefficient homomorphism (`jetMapHom_jetPow`);
* in particular reduction of the modulus (`jetReductionMap_jetPow`).

The class of a power does not depend on the length used to compute it
(`of_jet_power_long`, from `jet_power_length`), and a coefficient homomorphism
maps the power program to the power program (`jet_map_power`). The statements
for divided-power tables are in `TableInternalPowerMap`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (same_through_at)
open TableRing (atLength)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- An entry of a power below the shorter of two lengths does not depend on the length. -/
theorem jet_power_entry_long (q F R S N M Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] entry (jetPower q F R S M Z m) i ≐ entry (jetPower q F R S N Z m) i :=
  same_through_at (jet_power_length q F R S M N Z i m (lt_of_lt_of_le hi hM) hi) (le_refl i)

/-- The class of a power does not depend on the length used to compute it. -/
theorem of_jet_power_long (c : TableContext Γ) (M Z m : PTm n) (hM : Γ ⊢[PRAAx] le c.N M) :
    ofJet c (jetPower c.q c.F c.R c.S M Z m) = ofJet c (jetPower c.q c.F c.R c.S c.N Z m) := by
  refine congrArg Jet.mk (TableRing.of_table_prefix c _ _ ?_)
  ipra_enter [hi] with [hM] using [subst_jetPower,subst_entry]
  exact jet_power_entry_long _ _ _ _ _ _ _ _ _ hi hM

variable [ModularCoefficients]

/-- Restriction to a shorter length commutes with the internal power. -/
theorem restrictJet_jetPow (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (A : Jet c) (j : PTm n) :
    restrictJet c i hi (jetPow c A j) = jetPow (atLength c i) (restrictJet c i hi A) j := by
  induction A using jet_ind c with
  | _ T => exact of_jet_power_long (atLength c i) c.N T j hi

/-- The map induced by a coefficient homomorphism commutes with the internal power. -/
theorem jetMapHom_jetPow (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x) (A : Jet c) (j : PTm n) :
    jetMapHom c b f x hom (jetPow c A j) = jetPow (atLength b c.N) (jetMapHom c b f x hom A) j := by
  induction A using jet_ind c with
  | _ T =>
    exact of_jet_congr _ (jet_map_power f c.q c.F c.R c.S b.q b.F b.R b.S x c.N T j hom)

#print axioms jet_power_entry_long
#print axioms of_jet_power_long
#print axioms restrictJet_jetPow
#print axioms jetMapHom_jetPow

section Monic

open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open TableRing (reducedContext)
open CoordinateCoefficients PackedMonicCoefficients

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- Reduction of the modulus commutes with the internal power. -/
theorem jetReductionMap_jetPow (c : TableContext Γ) (Q T : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (A : Jet c) (j : PTm n) :
    jetReductionMap c Q T hQ dv (jetPow c A j) =
      jetPow (reducedContext c Q T c.N hQ) (jetReductionMap c Q T hQ dv A) j :=
  jetMapHom_jetPow c (reducedContext c Q T c.N hQ) _ _ _ A j

#print axioms jetReductionMap_jetPow

end Monic

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
