import IPRADerivations.Algebra.DividedPowers.InitialMap
import IPRADerivations.Algebra.DividedPowers.TangentCoordinate
import IPRADerivations.Algebra.DividedPowers.OddMapQuadratic
import IPRADerivations.Algebra.DividedPowers.OddMapReduction
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # Realizing a ground-ring tangent in an extension of table coefficients

Take the initial coefficient before extending scalars. This supplies
a source code for the denominator slope. Only the target table ring
needs a square root of the tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open RationalMap Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {c b : TableContext Γ} {f : PTm 2} {x : PTm n}

theorem initial_map_code (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (hn : Γ ⊢[PRAAx] le one c.N) (u : Carrier c) :
    ∃ a : PTm n, initialMap c b f x hom hn u = constantTable b (inst2 f a x) := by
  induction u using table_ind c
  exact ⟨_, rfl⟩

theorem tangent_realization {R : Type*} [CommRing R] {v : R} {V P : Polynomial R} {d δ : ℕ}
    (h : TangentCoordinate v (-(δ : R)) V P d)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (hn : Γ ⊢[PRAAx] le one c.N) (a α j : PTm n)
    (odd : Γ ⊢[PRAAx] rem b.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num δ) b.q ≐ one)
    (square : Γ ⊢[PRAAx] coeffMul b.q b.F b.R b.S α α ≐
      coeffScale b.q b.F (pred b.q) (coeffScalar b.q b.F b.R b.S (num δ)))
    (τ : R →+* Carrier c) (base : τ v = constantTable c a) :
    ∃ (a₁ : PTm n) (U Q W : Polynomial (Carrier b)),
      OddIdentities (constantTable b (inst2 f a x)) (constantTable b α) U Q W d ∧
      U.coeff 0 = 0 ∧ Q.coeff 0 = 1 ∧ Q.coeff 1 = constantTable b (inst2 f a₁ x) ∧
      Q.coeff 1 = initialMap c b f x hom hn (τ (P.coeff 1)) := by
  let χ := (initialMap c b f x hom hn).comp τ
  have sq : constantTable b α ^ 2 = χ (-(δ : R)) := by
    rw [_root_.sq, map_neg, map_natCast, ← table_scalar_num]
    exact (constant_table_mul b α α).symm.trans ((constant_table_congr b square).trans
      (of_table_const_neg b _))
  have twoUnit : IsUnit (2 : Carrier b) :=
    isUnit_iff_exists_inv.mpr ⟨_, (table_double_half b odd _).trans (constant_table_one b)⟩
  obtain ⟨i, hi⟩ := (quadratic_speed_unit b _ j α inv square).exists_right_inv
  have coord := (h.map χ).with_speed sq
  have value : χ v = constantTable b (inst2 f a x) := by
    rw [RingHom.comp_apply, base, initialMap_constant]
  obtain ⟨a₁, slope⟩ := initial_map_code hom hn (τ (P.coeff 1))
  have ids := (coord.toOddMap twoUnit hi).identities
  rw [value] at ids
  exact ⟨a₁, _, _, _, ids, coord.v0, coord.p0, (Polynomial.coeff_map _ _).trans slope,
    Polynomial.coeff_map _ _⟩

#print axioms initial_map_code
#print axioms tangent_realization

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
