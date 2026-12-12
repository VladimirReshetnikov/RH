import IPRADerivations.Algebra.QuadraticOrder

/-!
# One Newton step for an approximate isometry of Hermitian forms over a quadratic order

The Hermitian version of `Algebra/IsometryNewtonStep`. Let `G`, `G'` be `k × k` matrices over the
order `ℤ[ω]`, `ω² = a + b ω`, with `G` Hermitian (`Gᴴ = G`, the conjugate transpose), and let `F`
satisfy

    Fᴴ G' F = G + c · E,   E Hermitian,   c fixed by the conjugation.

Put `d = det G`, `A = adj G` and `F₁ = F · (2d · 1 − c · A E)`. Then

    F₁ᴴ G' F₁ = 4d² · G + c² · (c · E A E A E − 3d · E A E).

So an approximate isometry of Hermitian lattices whose defect is a multiple of `c` is corrected to an
isometry from `(2d)² G` to `G'` whose defect is a multiple of `c²`. With `a = −D`, `b = 1` this is the
order of the CM field of the proof plan, and with `c = p^t` it is one step of the local lifting of an
isometry of definite unitary lattices from precision `p^t` to precision `p^(2t)`.

* `ring_hermitian_newton_step`: the identity for matrices over a commutative ring with an involution.
  The determinant of a Hermitian matrix is fixed by the involution and its adjugate is Hermitian, so
  the conjugate transpose of the correction is `(2d − c · E A) Fᴴ` and the computation is that of
  the symmetric case.
* `hermitian_newton_step`: the identity as an iPRA derivation between matrices over the order with
  integer-term coordinates (`Algebra/QuadraticOrder`), one theorem for every size `k`, for arbitrary
  terms `a`, `b`, arbitrary matrices and an arbitrary context.

The size `k` is a numeral of the metatheory. Nothing is divided and the factor `(2d)²` is kept.
-/

namespace LeanProofs.IPRA.Algebra.HermitianNewtonStep

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm

/-! ## The identity over a commutative ring with an involution -/

theorem ring_hermitian_newton_step {k : ℕ} {S : Type*} [CommRing S] [StarRing S]
    (G G' F E : Matrix (Fin k) (Fin k) S) (c : S)
    (hG : Gᴴ = G) (hE : Eᴴ = E) (hc : star c = c) (h : Fᴴ * G' * F = G + c • E) :
    (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (G.adjugate * E)))ᴴ * G' *
        (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (G.adjugate * E))) =
      (4 * (G.det * G.det)) • G + (c * c) • (c • (E * (G.adjugate * (E * (G.adjugate * E)))) -
        (3 * G.det) • (E * (G.adjugate * E))) := by
  have hd : star G.det = G.det := by rw [← Matrix.det_conjTranspose, hG]
  have hA : (G.adjugate)ᴴ = G.adjugate := by rw [Matrix.adjugate_conjTranspose, hG]
  have AG : G.adjugate * G = G.det • (1 : Matrix (Fin k) (Fin k) S) := Matrix.adjugate_mul G
  have GA : G * G.adjugate = G.det • (1 : Matrix (Fin k) (Fin k) S) := Matrix.mul_adjugate G
  have AGX : ∀ X : Matrix (Fin k) (Fin k) S, G.adjugate * (G * X) = G.det • X := fun X => by
    rw [← Matrix.mul_assoc, AG, Matrix.smul_mul, Matrix.one_mul]
  have GAX : ∀ X : Matrix (Fin k) (Fin k) S, G * (G.adjugate * X) = G.det • X := fun X => by
    rw [← Matrix.mul_assoc, GA, Matrix.smul_mul, Matrix.one_mul]
  have hL : (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (G.adjugate * E)))ᴴ =
      ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (E * G.adjugate)) * Fᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_mul', star_ofNat, hE, hA, hd, hc]
  have key : ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (E * G.adjugate)) * Fᴴ * G' *
        (F * ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (G.adjugate * E))) =
      ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (E * G.adjugate)) * (G + c • E) *
        ((2 * G.det) • (1 : Matrix (Fin k) (Fin k) S) - c • (G.adjugate * E)) := by
    rw [← h]
    simp only [Matrix.mul_assoc]
  rw [hL, key]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, AGX, GAX, AG, smul_sub,
    smul_add, smul_smul]
  module

/-! ## The identity between matrices over the order -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- The corrected map `F · (2 (det G) · 1 − c · adj G · E)`. -/
def correct (G F E : QMat k n) (c : QT n) : QMat k n :=
  QMat.mul a b F
    (QMat.sub (QMat.smul a b (QT.mul a b (QT.ofInt (ZT.natLit 2)) (QMat.det a b G)) QMat.one)
      (QMat.smul a b c (QMat.mul a b (QMat.adj a b G) E)))

/-- `E · adj G · E`. -/
def quad (G E : QMat k n) : QMat k n := QMat.mul a b E (QMat.mul a b (QMat.adj a b G) E)

/-- `E · adj G · E · adj G · E`. -/
def cubic (G E : QMat k n) : QMat k n :=
  QMat.mul a b E (QMat.mul a b (QMat.adj a b G) (quad a b G E))

/-- **One Newton step for Hermitian forms.** If `G` and `E` are Hermitian, `c` is fixed by the
conjugation and `Fᴴ G' F = G + c E`, then the corrected map `F₁ = F (2d − c · adj G · E)`,
`d = det G`, satisfies `F₁ᴴ G' F₁ = 4d² G + c² (c · E adj G E adj G E − 3d · E adj G E)`. -/
theorem hermitian_newton_step (G G' F E : QMat k n) (c : QT n)
    (hG : Γ ⊢[PRAAx] QMat.eqFm (QMat.conjTranspose b G) G)
    (hE : Γ ⊢[PRAAx] QMat.eqFm (QMat.conjTranspose b E) E)
    (hc : Γ ⊢[PRAAx] QT.eqFm (QT.conj b c) c)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F)
      (QMat.add G (QMat.smul a b c E))) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b (correct a b G F E c)) G')
        (correct a b G F E c))
      (QMat.add
        (QMat.smul a b (QT.mul a b (QT.ofInt (ZT.natLit 4))
          (QT.mul a b (QMat.det a b G) (QMat.det a b G))) G)
        (QMat.smul a b (QT.mul a b c c)
          (QMat.sub (QMat.smul a b c (cubic a b G E))
            (QMat.smul a b (QT.mul a b (QT.ofInt (ZT.natLit 3)) (QMat.det a b G)) (quad a b G E))))) := by
  refine QMat.derive a b ?_
  have hG' := QMat.toQ_of_eqFm a b hG
  have hE' := QMat.toQ_of_eqFm a b hE
  have hc' := QT.toQ_eq a b hc
  have h' := QMat.toQ_of_eqFm a b h
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul, QMat.toQ_add, QMat.toQ_smul, QT.toQ_conj]
    at hG' hE' hc' h'
  have key := ring_hermitian_newton_step (QMat.toQ Γ a b G) (QMat.toQ Γ a b G') (QMat.toQ Γ a b F)
    (QMat.toQ Γ a b E) (QT.toQ Γ a b c) hG' hE' hc' h'
  simpa [correct, quad, cubic] using key

#print axioms ring_hermitian_newton_step
#print axioms hermitian_newton_step

end LeanProofs.IPRA.Algebra.HermitianNewtonStep
