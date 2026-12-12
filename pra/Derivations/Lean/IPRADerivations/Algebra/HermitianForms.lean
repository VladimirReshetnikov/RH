import IPRADerivations.Algebra.QuadraticOrder

/-!
# Determinants of Hermitian matrices over a quadratic order

First facts about `k × k` matrices over the order `ℤ[ω]`, `ω² = a + b ω`, in the representation of
`Algebra/QuadraticOrder`. Each is a Mathlib identity read as an iPRA derivation, for every size `k`
and for arbitrary terms in an arbitrary context.

* `mul_adj`, `adj_mul`: `M · adj M = adj M · M = (det M) · 1`;
* `det_mul`: `det (M N) = det M · det N`;
* `det_conjTranspose`: `det Mᴴ` is the conjugate of `det M`;
* `det_hermitian`: the determinant of a Hermitian matrix is fixed by the conjugation;
* `mul_conj`: `z · z̄ = N(z)` with the norm `N(re + im ω) = re² + b · re · im − a · im²`;
* `det_isometry`: if `Fᴴ G' F = G` then `det G = conj (det F) · det G' · det F`, so the determinants of
  isometric Hermitian forms differ by the norm of `det F`;
* `im_zero_of_conj_fixed`, `det_hermitian_integral`: in an order with `b = 1` (`ω² = a + ω`, the CM
  order for `a = −D`) an element fixed by the conjugation has no `ω` part; in particular the
  determinant of a Hermitian matrix is a rational integer.

The last two are what makes "the determinant of a Hermitian lattice" an integer and "isometric
lattices have the same determinant up to a norm" a statement in the calculus; both are used
implicitly wherever the proof plan speaks of classes of definite unitary lattices of a given
determinant.
-/

namespace LeanProofs.IPRA.Algebra.HermitianForms

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- `M · adj M = (det M) · 1`. -/
theorem mul_adj (M : QMat k n) :
    Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b M (QMat.adj a b M))
      (QMat.smul a b (QMat.det a b M) QMat.one) :=
  QMat.derive a b (by simp [Matrix.mul_adjugate])

/-- `adj M · M = (det M) · 1`. -/
theorem adj_mul (M : QMat k n) :
    Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.adj a b M) M)
      (QMat.smul a b (QMat.det a b M) QMat.one) :=
  QMat.derive a b (by simp [Matrix.adjugate_mul])

/-- `det (M N) = det M · det N`. -/
theorem det_mul (M N : QMat k n) :
    Γ ⊢[PRAAx] QT.eqFm (QMat.det a b (QMat.mul a b M N))
      (QT.mul a b (QMat.det a b M) (QMat.det a b N)) :=
  QT.derive a b (by simp [Matrix.det_mul])

/-- `det Mᴴ` is the conjugate of `det M`. -/
theorem det_conjTranspose (M : QMat k n) :
    Γ ⊢[PRAAx] QT.eqFm (QMat.det a b (QMat.conjTranspose b M)) (QT.conj b (QMat.det a b M)) :=
  QT.derive a b (by simp [Matrix.det_conjTranspose])

/-- The determinant of a Hermitian matrix is fixed by the conjugation. -/
theorem det_hermitian (G : QMat k n) (hG : Γ ⊢[PRAAx] QMat.eqFm (QMat.conjTranspose b G) G) :
    Γ ⊢[PRAAx] QT.eqFm (QT.conj b (QMat.det a b G)) (QMat.det a b G) := by
  refine QT.derive a b ?_
  have h := QMat.toQ_of_eqFm a b hG
  simp only [QMat.toQ_conjTranspose] at h
  rw [QT.toQ_conj, QMat.toQ_det, ← Matrix.det_conjTranspose, h]

/-- The norm `re² + b · re · im − a · im²` of `re + im · ω`. -/
def norm (z : QT n) : ZT n := z.re * z.re + b * z.re * z.im - a * z.im * z.im

/-- `z · z̄ = N(z)`. -/
theorem mul_conj (z : QT n) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b z (QT.conj b z)) (QT.ofInt (norm a b z)) := by
  refine .andI (ZT.derive ?_) (ZT.derive ?_)
  · simp only [QT.mul, QT.conj, QT.ofInt, norm, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_neg]
    ring
  · simp only [QT.mul, QT.conj, QT.ofInt, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_natLit,
      Nat.cast_zero]
    ring

/-- If `Fᴴ G' F = G` then `det G = conj (det F) · det G' · det F`. -/
theorem det_isometry (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G) :
    Γ ⊢[PRAAx] QT.eqFm (QMat.det a b G)
      (QT.mul a b (QT.mul a b (QT.conj b (QMat.det a b F)) (QMat.det a b G')) (QMat.det a b F)) := by
  refine QT.derive a b ?_
  have h' := QMat.toQ_of_eqFm a b h
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at h'
  simp only [QT.toQ_mul, QT.toQ_conj, QMat.toQ_det]
  rw [← h', Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]

/-! ## Orders with `ω² = a + ω` -/

/-- In an order with `b = 1`, an element fixed by the conjugation has no `ω` part. -/
theorem im_zero_of_conj_fixed (z : QT n)
    (h : Γ ⊢[PRAAx] QT.eqFm (QT.conj (ZT.natLit 1) z) z) :
    Γ ⊢[PRAAx] ZT.eq z.im (ZT.natLit 0) := by
  have e := ZT.toZ_eq h.andE₁
  simp only [QT.conj, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_natLit, Nat.cast_one, one_mul] at e
  refine ZT.derive ?_
  simpa using e

/-- Over an order with `b = 1`, the determinant of a Hermitian matrix is a rational integer. -/
theorem det_hermitian_integral (G : QMat k n)
    (hG : Γ ⊢[PRAAx] QMat.eqFm (QMat.conjTranspose (ZT.natLit 1) G) G) :
    Γ ⊢[PRAAx] ZT.eq (QMat.det a (ZT.natLit 1) G).im (ZT.natLit 0) :=
  im_zero_of_conj_fixed _ (det_hermitian a (ZT.natLit 1) G hG)

#print axioms det_isometry
#print axioms det_hermitian_integral
#print axioms mul_conj

end LeanProofs.IPRA.Algebra.HermitianForms
