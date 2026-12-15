import IPRADerivations.Algebra.DividedPowers.TableSimpleLift
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.RamifiedQuadraticBasis

/-! # Lifting a ramified quadratic extension at variable precision

The simple residue presentation supplies the base homomorphism.
A coded square root of −p then determines the extension. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n}
  {L M : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] [CharZero L] [CommRing M]
  {π : L →+* ZMod p} {ι : L →+* M} {y : M}

theorem table_quadratic_lift (hp : p.Prime) (hq : c.q = pw (num p) k)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one c.N)
    (s : SimpleResiduePresentation π) (ext : RamifiedQuadraticBasis π ι y)
    (v : M) (z : PTm n)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S z z ≐
      coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F (num p) (coeffUnit c.q c.F c.R c.S))) :
    ∃ (φ : M →+* Carrier c) (a : PTm n),
      φ v = constantTable c a ∧ φ y = constantTable c z := by
  have dst : constantTable c z ^ 2 = -(p : Carrier c) := by
    rw [_root_.sq, ← constant_table_mul, constant_table_congr c sq, ← table_scalar_num]
    exact of_table_const_neg c _
  obtain ⟨base, _, _⟩ := table_simple_lift c hp hq hk s
  obtain ⟨τ, _, speed⟩ := ext.lift hp base dst
  obtain ⟨a, ha⟩ := initial_code c hd (τ v)
  refine ⟨(initialHom c hd).comp τ, a, ha.symm, ?_⟩
  rw [RingHom.comp_apply, speed]
  exact row_constant c hd z

#print axioms table_quadratic_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
