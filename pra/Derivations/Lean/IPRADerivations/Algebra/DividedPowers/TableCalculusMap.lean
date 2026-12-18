import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.DividedPowers.TablePicard

/-! # Coefficient homomorphisms and the calculus of divided-power tables

The map of table rings induced by a coefficient homomorphism commutes with
the slope (`coefficientMap_slope`). So it carries solutions to solutions:

* `jet_map_initial_unit`, `jet_map_initial_zero`: the image of a table with
  constant term one, or zero, has constant term one, or zero;
* `coefficientMap_linear_solution`: the image of a solution of `Z′ = a·Z`
  solves the equation with the image of `a`;
* `coefficientMap_log`: the image of a logarithm of `f` is a logarithm of the
  image of `f`.

With the uniqueness of solutions, the image of the exponential built by Picard
iteration is the exponential of the image. Reduction of the modulus and the
residue map of a ramified tower are instances. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The image of a table with constant term one has constant term one. -/
theorem jet_map_initial_unit (f : PTm 2) (Q D R S p I r s x M Z : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) (hM : Γ ⊢[PRAAx] le one M)
    (hZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffUnit Q D R S) :
    Γ ⊢[PRAAx] entry (jetMap f M x Z) zero ≐ coeffUnit p I r s :=
  (jet_map_at f M x Z zero hM).eqTrans
    ((congrInst2 f hZ (.eqRefl x)).eqTrans hom.andE₂.andE₁)

/-- The image of a table with constant term zero has constant term zero. -/
theorem jet_map_initial_zero (f : PTm 2) (Q D R S p I r s x M Z : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) (hM : Γ ⊢[PRAAx] le one M)
    (hZ : Γ ⊢[PRAAx] entry Z zero ≐ coeffZero Q D) :
    Γ ⊢[PRAAx] entry (jetMap f M x Z) zero ≐ coeffZero p I :=
  (jet_map_at f M x Z zero hM).eqTrans
    ((congrInst2 f hZ (.eqRefl x)).eqTrans hom.andE₁)

variable [ModularCoefficients] (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (len : Γ ⊢[PRAAx] le b.N c.N)

include hom len in
/-- The image of a solution of `Z′ = a·Z` solves the equation with the image of `a`. -/
theorem coefficientMap_linear_solution {Z a : PTm n}
    (h : slope c Z = ofTable c a * ofTable c Z) :
    slope b (jetMap f (succ c.N) x Z) =
      ofTable b (jetMap f c.N x a) * ofTable b (jetMap f (succ c.N) x Z) := by
  have e := congrArg (coefficientMap c b f x hom len) h
  rw [coefficientMap_slope, map_mul, coefficientMap_table c b f x hom len a,
    coefficientMap_table_long c b f x hom len (succ c.N) Z (le_trans len (le_succ_self _))] at e
  exact e

include hom len in
/-- The image of a logarithm of `g` is a logarithm of the image of `g`. -/
theorem coefficientMap_log {g h : PTm n} (e : slope c h * ofTable c g = slope c g) :
    slope b (jetMap f (succ c.N) x h) * ofTable b (jetMap f (succ c.N) x g) =
      slope b (jetMap f (succ c.N) x g) := by
  have e' := congrArg (coefficientMap c b f x hom len) e
  rw [map_mul, coefficientMap_slope, coefficientMap_slope,
    coefficientMap_table_long c b f x hom len (succ c.N) g (le_trans len (le_succ_self _))] at e'
  exact e'

#print axioms jet_map_initial_unit
#print axioms jet_map_initial_zero
#print axioms coefficientMap_linear_solution
#print axioms coefficientMap_log

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
