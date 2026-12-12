import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Algebra.TraceFormExact

/-!
# Isometries of Hermitian lattices compose and invert

For `k × k` matrices over the order `ℤ[ω]`, `ω² = a + b ω`, say that `F` is an isometry from `G` to `G'`
when `Fᴴ G' F = G` (so `F` maps the lattice with Gram matrix `G` into the one with Gram matrix `G'`).

* `isometry_refl`: the identity is an isometry from `G` to `G`;
* `isometry_trans`: if `F` is an isometry from `G` to `G'` and `F'` one from `G'` to `G''`, then `F' F`
  is an isometry from `G` to `G''`;
* `isometry_symm`: if moreover `N(det F) = 1`, i.e. `conj(det F) · det F = 1`, then
  `F⁻¹ = conj(det F) · adj F` is an isometry from `G'` to `G` (`inverseT`);
* `automorphism_det_norm`: if `Fᴴ G F = G` and `N(det G)` is a positive natural number, then
  `N(det F) = 1`.

So the isometries with determinant of norm one are the morphisms of a groupoid on Gram matrices, and
every automorphism of a nondegenerate Hermitian lattice is one of them: it is invertible over the
order. This is the structure in which the proof plan speaks of isometry classes and of the finite
automorphism group of a definite unitary lattice.

Over a commutative ring with an involution: `iso_trans`, `iso_symm`; over a quadratic algebra:
`norm_mul_eq` (`star f · g · f = g` gives `N(f) · N(g) = N(g)`).

The rank `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.IsometryGroupoid

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm
open LeanProofs.IPRA.Algebra.HermitianForms (norm det_isometry)
open LeanProofs.IPRA.Algebra.TraceFormExact (cancel_nat)

/-! ## Over a commutative ring with an involution -/

section Ring

variable {S : Type*} [CommRing S] [StarRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iso_trans (G G' G'' F F' : Matrix ι ι S) (h₁ : Fᴴ * G' * F = G)
    (h₂ : F'ᴴ * G'' * F' = G') : (F' * F)ᴴ * G'' * (F' * F) = G := by
  rw [Matrix.conjTranspose_mul, ← h₁, ← h₂]
  simp only [Matrix.mul_assoc]

theorem iso_symm (G G' F : Matrix ι ι S) (h : Fᴴ * G' * F = G) (hu : star F.det * F.det = 1) :
    (star F.det • F.adjugate)ᴴ * G * (star F.det • F.adjugate) = G' := by
  have hinv : F * (star F.det • F.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hu, one_smul]
  have hinv' : (star F.det • F.adjugate)ᴴ * Fᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
  calc (star F.det • F.adjugate)ᴴ * G * (star F.det • F.adjugate)
      = ((star F.det • F.adjugate)ᴴ * Fᴴ) * G' * (F * (star F.det • F.adjugate)) := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = G' := by rw [hinv', hinv, Matrix.one_mul, Matrix.mul_one]

end Ring

/-- In a quadratic algebra, `star f · g · f = g` gives `N(f) · N(g) = N(g)`. -/
theorem norm_mul_eq {R : Type*} [CommRing R] {a b : R} (f g : QuadraticAlgebra R a b)
    (h : star f * g * f = g) :
    QuadraticAlgebra.norm f * QuadraticAlgebra.norm g = QuadraticAlgebra.norm g := by
  have hP : star f * f * g = g := by
    calc star f * f * g = star f * g * f := by ring
      _ = g := h
  have hre := congrArg QuadraticAlgebra.re hP
  have him := congrArg QuadraticAlgebra.im hP
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star] at hre him
  simp only [QuadraticAlgebra.norm_def]
  linear_combination (g.re + b * g.im) * hre - (a * g.im) * him

/-! ## Matrices over the order -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- The identity is an isometry. -/
theorem isometry_refl (G : QMat k n) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b QMat.one) G) QMat.one) G :=
  QMat.derive a b (by simp)

/-- Isometries compose. -/
theorem isometry_trans (G G' G'' F F' : QMat k n)
    (h₁ : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G)
    (h₂ : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F') G'') F') G') :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b (QMat.mul a b F' F)) G'') (QMat.mul a b F' F))
      G := by
  refine QMat.derive a b ?_
  have e₁ := QMat.toQ_of_eqFm a b h₁
  have e₂ := QMat.toQ_of_eqFm a b h₂
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at e₁ e₂ ⊢
  exact iso_trans _ _ _ _ _ e₁ e₂

/-- The inverse `conj(det F) · adj F` of a matrix with determinant of norm one. -/
def inverseT (F : QMat k n) : QMat k n :=
  QMat.smul a b (QT.conj b (QMat.det a b F)) (QMat.adj a b F)

/-- An isometry with determinant of norm one has an inverse isometry. -/
theorem isometry_symm (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G)
    (hu : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (QT.conj b (QMat.det a b F)) (QMat.det a b F)) QT.one) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b (inverseT a b F)) G) (inverseT a b F)) G' := by
  refine QMat.derive a b ?_
  have e := QMat.toQ_of_eqFm a b h
  have eu := QT.toQ_eq a b hu
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at e
  simp only [QT.toQ_mul, QT.toQ_conj, QT.toQ_one, QMat.toQ_det] at eu
  simp only [inverseT, QMat.toQ_conjTranspose, QMat.toQ_mul, QMat.toQ_smul, QT.toQ_conj,
    QMat.toQ_det, QMat.toQ_adj]
  exact iso_symm _ _ _ e eu

/-- The norm of an element of the order, read as the norm of the quadratic algebra. -/
theorem toZ_norm_eq (w : QT n) :
    ZT.toZ Γ (norm a b w) = QuadraticAlgebra.norm (QT.toQ Γ a b w) := by
  simp [norm, QuadraticAlgebra.norm_def]

/-- **An automorphism of a nondegenerate Hermitian lattice has determinant of norm one.** -/
theorem automorphism_det_norm (G F : QMat k n) {c d : PTm n}
    (hc : Γ ⊢[PRAAx] c ≐ ConciseIPRA.PTm.succ d)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b (QMat.det a b G)) (ZT.ofNat c))
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G) F) G) :
    Γ ⊢[PRAAx] ZT.eq (norm a b (QMat.det a b F)) (ZT.natLit 1) := by
  refine cancel_nat hc (ZT.derive ?_)
  have hd := QT.toQ_eq a b (det_isometry (Γ := Γ) a b G G F h)
  simp only [QT.toQ_mul, QT.toQ_conj] at hd
  have key := norm_mul_eq _ _ hd.symm
  rw [← toZ_norm_eq, ← toZ_norm_eq] at key
  have hN' := ZT.toZ_eq hN
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_natLit, Nat.cast_one] at hN' ⊢
  linear_combination key - (ZT.toZ Γ (norm a b (QMat.det a b F)) - 1) * hN'

#print axioms isometry_trans
#print axioms isometry_symm
#print axioms automorphism_det_norm

end LeanProofs.IPRA.Algebra.IsometryGroupoid
