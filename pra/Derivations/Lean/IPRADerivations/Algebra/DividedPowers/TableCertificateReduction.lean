import IPRADerivations.Algebra.DividedPowers.RationalMapData
import IPRADerivations.Algebra.DividedPowers.CurveMotionMap
import IPRADerivations.Algebra.DividedPowers.ThetaModulusReduction

/-! # The curve equation, the velocity equations and a rational map certificate under a change of coefficients

`on_curve_map`, `motion_map` and `rational_map_data_map` transport three
statements of the table ring along any ring homomorphism of table rings whose
values on classes and on slopes are known. The homomorphism `coefficientMap`
induced by a coefficient homomorphism `f` has such values: with
`σ = jetMap f (succ c.N) x`, the class of `Y` goes to the class of `σ Y`
(`coefficient_map_value`) and the slope of `Y` to the slope of `σ Y`
(`coefficientMap_slope`). Hence

* `on_curve_coefficient_map`, `motion_coefficient_map`: the equation of the
  curve and the two velocity equations;
* `rational_map_data_coefficient_map`: the certificate `RationalMapData` of
  a rational map;

pass to the target packet, at any table length `b.N ≤ c.N`. For a monic
packet and a modulus dividing the source modulus the homomorphism is
`reductionMap`, and no homomorphism is among the hypotheses
(`rational_map_data_reduce`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (len : Γ ⊢[PRAAx] le b.N c.N)

/-- The image of a class, with the map applied one entry beyond the source length. -/
theorem coefficient_map_value (Y : PTm n) :
    coefficientMap c b f x hom len (ofTable c Y) = ofTable b (jetMap f (succ c.N) x Y) :=
  coefficientMap_table_long c b f x hom len (succ c.N) Y
    (le_trans len (le_of_lt (Common.lt_succ_of_le (le_refl c.N))))

include hom len in
theorem on_curve_coefficient_map {a u y : PTm n} (p : onCurve c a u y) :
    onCurve b (jetMap f (succ c.N) x a) (jetMap f (succ c.N) x u) (jetMap f (succ c.N) x y) :=
  on_curve_map (coefficientMap c b f x hom len) (jetMap f (succ c.N) x)
    (coefficient_map_value c b f x hom len) p

theorem motion_coefficient_map {a u y : PTm n} {r : Carrier c} (v : motion c a u y r) :
    motion b (jetMap f (succ c.N) x a) (jetMap f (succ c.N) x u) (jetMap f (succ c.N) x y)
      (coefficientMap c b f x hom len r) :=
  motion_map (coefficientMap c b f x hom len) (jetMap f (succ c.N) x)
    (coefficient_map_value c b f x hom len) (coefficientMap_slope c b f x hom len) v

/-- A rational map certificate is carried by a coefficient homomorphism, to any shorter table. -/
theorem rational_map_data_coefficient_map {a u v X V A B C : PTm n} {μ : Carrier c}
    (h : RationalMapData c a u v X V A B C μ) :
    RationalMapData b (jetMap f (succ c.N) x a) (jetMap f (succ c.N) x u)
      (jetMap f (succ c.N) x v) (jetMap f (succ c.N) x X) (jetMap f (succ c.N) x V)
      (jetMap f (succ c.N) x A) (jetMap f (succ c.N) x B) (jetMap f (succ c.N) x C)
      (coefficientMap c b f x hom len μ) :=
  rational_map_data_map c b (coefficientMap c b f x hom len) (jetMap f (succ c.N) x)
    (coefficient_map_value c b f x hom len) (coefficientMap_slope c b f x hom len) h

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

/-- A rational map certificate over a monic packet reduces modulo every divisor of the modulus, at
every shorter length. -/
theorem rational_map_data_reduce (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {a u v X V A B C : PTm n} {μ : Carrier c} (h : RationalMapData c a u v X V A B C μ) :
    let π := projectJet Q c.F (succ c.N)
    RationalMapData (reducedContext c Q T i hQ) (π a) (π u) (π v) (π X) (π V) (π A) (π B) (π C)
      (reductionMap c Q T i hQ dv hi μ) :=
  rational_map_data_coefficient_map c (reducedContext c Q T i hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi h

#print axioms coefficient_map_value
#print axioms on_curve_coefficient_map
#print axioms motion_coefficient_map
#print axioms rational_map_data_coefficient_map
#print axioms rational_map_data_reduce

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
