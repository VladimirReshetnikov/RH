import IPRADerivations.Core.LinearAlgebra

/-!
# One Newton step for an approximate isometry of symmetric forms

Let `G`, `G'` be `k × k` integer matrices with `G` symmetric, and let `F` be an approximate isometry
from `G` to `G'` with a defect that is a multiple of `c`:

    Fᵀ G' F = G + c · E,   E symmetric.

Put `d = det G`, `A = adj G` and `F₁ = F · (2d · 1 − c · A E)`. Then

    F₁ᵀ G' F₁ = 4d² · G + c² · (c · E A E A E − 3d · E A E).

So `F₁` is an isometry from `(2d)² G` to `G'` up to a defect that is a multiple of `c²`, and
`F₁ = 2d · F − c · F A E` agrees with `2d · F` modulo `c`. With `c = p^t` this is one step of the
lifting of an isometry modulo `p^t` to an isometry modulo `p^(2t)`, at the cost of the factor
`(2d)²`: the Newton form of the local isometry lifting in the determinant chapter of the proof plan
(the series form is `S = (1 + D)^(-1/2)`, see `Combinatorics/CentralBinomialSeries`).

* `ring_newton_step`: the identity for matrices over an arbitrary commutative ring, from
  `A G = G A = d · 1` and the symmetry of `A` and `E`.
* `isometry_newton_step`: the same identity as an iPRA derivation between integer-term matrices,
  one theorem for every size `k`, for arbitrary terms in an arbitrary context. Its three hypotheses
  are derivations of the matrix equations `Gᵀ = G`, `Eᵀ = E` and `Fᵀ G' F = G + c E`.

The size `k` is a numeral of the metatheory, as everywhere in `Core/LinearAlgebra`. Nothing here
divides: the statement is an identity, and the factor `(2d)²` is kept.
-/

namespace LeanProofs.IPRA.Algebra.IsometryNewtonStep

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm

/-! ## The identity over a commutative ring -/

theorem ring_newton_step {k : ℕ} {R : Type*} [CommRing R] (G G' F E : Matrix (Fin k) (Fin k) R)
    (c : R) (hG : Gᵀ = G) (hE : Eᵀ = E) (h : Fᵀ * G' * F = G + c • E) :
    (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (G.adjugate * E)))ᵀ * G' *
        (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (G.adjugate * E))) =
      (4 * G.det ^ 2) • G + (c ^ 2) • (c • (E * (G.adjugate * (E * (G.adjugate * E)))) -
        (3 * G.det) • (E * (G.adjugate * E))) := by
  have hA : (G.adjugate)ᵀ = G.adjugate := by rw [Matrix.adjugate_transpose, hG]
  have AG : G.adjugate * G = G.det • (1 : Matrix (Fin k) (Fin k) R) := Matrix.adjugate_mul G
  have GA : G * G.adjugate = G.det • (1 : Matrix (Fin k) (Fin k) R) := Matrix.mul_adjugate G
  have AGX : ∀ X : Matrix (Fin k) (Fin k) R, G.adjugate * (G * X) = G.det • X := fun X => by
    rw [← Matrix.mul_assoc, AG, Matrix.smul_mul, Matrix.one_mul]
  have GAX : ∀ X : Matrix (Fin k) (Fin k) R, G * (G.adjugate * X) = G.det • X := fun X => by
    rw [← Matrix.mul_assoc, GA, Matrix.smul_mul, Matrix.one_mul]
  have hL : (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (G.adjugate * E)))ᵀ =
      ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (E * G.adjugate)) * Fᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hE, hA]
  have key : ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (E * G.adjugate)) * Fᵀ * G' *
        (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (G.adjugate * E))) =
      ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (E * G.adjugate)) * (G + c • E) *
        ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) R) - c • (G.adjugate * E)) := by
    rw [← h]
    simp only [Matrix.mul_assoc]
  rw [hL, key]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, AGX, GAX, AG, smul_sub,
    smul_add, smul_smul]
  module

/-! ## The identity between integer-term matrices -/

variable {k n : ℕ} {Γ : List (Fm PTm n)}

/-- A conjunct of a finite conjunction. -/
theorem conjFin_elim {k : ℕ} {f : Fin k → Fm PTm n} (h : Γ ⊢[PRAAx] conjFin f) (i : Fin k) :
    Γ ⊢[PRAAx] f i := by
  match k, f, h, i with
  | 0, _, _, i => exact i.elim0
  | 1, f, h, i =>
    have e : i = 0 := Subsingleton.elim _ _
    subst e
    exact h
  | _ + 2, f, h, i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.andE₁
    · exact conjFin_elim (f := fun i => f i.succ) h.andE₂ j

/-- A derived matrix equation gives equal matrices over the ring of terms. -/
theorem toZ_of_eqFm {M N : Mat k n} (h : Γ ⊢[PRAAx] Mat.eqFm M N) : Mat.toZ Γ M = Mat.toZ Γ N := by
  ext i j
  exact ZT.toZ_eq (conjFin_elim (conjFin_elim h i) j)

/-- The corrected map `F · (2 (det G) · 1 − c · adj G · E)`. -/
def correct (G F E : Mat k n) (c : ZT n) : Mat k n :=
  Mat.mul F (Mat.sub (Mat.smul (ZT.natLit 2 * Mat.det G) Mat.one) (Mat.smul c (Mat.mul (Mat.adj G) E)))

/-- `E · adj G · E`. -/
def quad (G E : Mat k n) : Mat k n := Mat.mul E (Mat.mul (Mat.adj G) E)

/-- `E · adj G · E · adj G · E`. -/
def cubic (G E : Mat k n) : Mat k n := Mat.mul E (Mat.mul (Mat.adj G) (quad G E))

/-- **One Newton step.** If `G` and `E` are symmetric and `Fᵀ G' F = G + c E`, then the corrected map
`F₁ = F (2d − c · adj G · E)`, `d = det G`, satisfies
`F₁ᵀ G' F₁ = 4d² G + c² (c · E adj G E adj G E − 3d · E adj G E)`. -/
theorem isometry_newton_step (G G' F E : Mat k n) (c : ZT n)
    (hG : Γ ⊢[PRAAx] Mat.eqFm (Mat.transpose G) G)
    (hE : Γ ⊢[PRAAx] Mat.eqFm (Mat.transpose E) E)
    (h : Γ ⊢[PRAAx] Mat.eqFm (Mat.mul (Mat.mul (Mat.transpose F) G') F) (Mat.add G (Mat.smul c E))) :
    Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (correct G F E c)) G') (correct G F E c))
      (Mat.add (Mat.smul (ZT.natLit 4 * ZT.sq (Mat.det G)) G)
        (Mat.smul (ZT.sq c)
          (Mat.sub (Mat.smul c (cubic G E)) (Mat.smul (ZT.natLit 3 * Mat.det G) (quad G E))))) := by
  refine Mat.derive ?_
  have hG' := toZ_of_eqFm hG
  have hE' := toZ_of_eqFm hE
  have h' := toZ_of_eqFm h
  simp only [Mat.toZ_transpose, Mat.toZ_mul, Mat.toZ_add, Mat.toZ_smul] at hG' hE' h'
  have key := ring_newton_step (Mat.toZ Γ G) (Mat.toZ Γ G') (Mat.toZ Γ F) (Mat.toZ Γ E)
    (ZT.toZ Γ c) hG' hE' h'
  simpa [correct, quad, cubic] using key

#print axioms ring_newton_step
#print axioms isometry_newton_step

end LeanProofs.IPRA.Algebra.IsometryNewtonStep
