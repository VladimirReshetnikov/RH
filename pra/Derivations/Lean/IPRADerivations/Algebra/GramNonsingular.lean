import IPRADerivations.Algebra.GramDefinite
import IPRADerivations.Algebra.TraceFormExact

/-!
# A Gram form with a nonsingular matrix is positive definite

Let `B` be a `k × k` matrix over the order `ℤ[ω]`, `ω² = a + b ω`, whose determinant has a positive
norm: `N(det B) = c` for a natural term `c ≥ 1`.

* `kernel_zero`: if `B x = 0` then `x = 0`. From `adj B · B = (det B) · 1` one gets
  `(det B) · x = 0`; multiplying by the conjugate of `det B` gives `N(det B) · x = 0`, and the positive
  integer `N(det B)` is cancelled in the calculus (`TraceFormExact.cancel_order`).
* `gram_positive_definite`: over the order `ω² − ω + D = 0`, `D = D' + 1`, if `xᴴ (Bᴴ B) x = 0` then
  `x = 0`.

With `Algebra/GramPositive.gram_hnorm_nonneg` this is positive definiteness of the Hermitian form with
Gram matrix `Bᴴ B`: its value at every vector is a nonnegative rational integer, and it is `0` only at
`x = 0`. This is "definite" for a unitary lattice of the proof plan presented by a nonsingular matrix
`B` of a basis.

Over a commutative ring: `det_smul_eq_zero`, `B x = 0` gives `(det B) • x = 0`.

The rank `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.GramNonsingular

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.GramPositive
open LeanProofs.IPRA.Algebra.GramDefinite
open LeanProofs.IPRA.Algebra.TraceFormExact (cancel_int cancel_order)

/-- Over a commutative ring, `B x = 0` gives `(det B) • x = 0`. -/
theorem det_smul_eq_zero {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι S) (x : ι → S) (h : B *ᵥ x = 0) : B.det • x = 0 := by
  have e := congrArg (fun v => B.adjugate *ᵥ v) h
  simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] using e

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- **A matrix whose determinant has positive norm has trivial kernel.** -/
theorem kernel_zero (B : QMat k n) (x : QVec k n) {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b (QMat.det a b B)) (ZT.ofNat c))
    (h : ∀ i, Γ ⊢[PRAAx] QT.eqFm (mulVec a b B x i) QT.zero) (i : Fin k) :
    Γ ⊢[PRAAx] QT.eqFm (x i) QT.zero := by
  have hv : QMat.toQ Γ a b B *ᵥ toQv Γ a b x = 0 := by
    rw [← toQ_mulVec]
    funext j
    simpa [toQv] using QT.toQ_eq a b (h j)
  have hd := congrFun (det_smul_eq_zero _ _ hv) i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toQv, ← QMat.toQ_det] at hd
  have hn : QT.toQ Γ a b (QT.ofInt (norm a b (QMat.det a b B))) =
      star (QT.toQ Γ a b (QMat.det a b B)) * QT.toQ Γ a b (QMat.det a b B) := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QT.toQ_re, QT.ofInt]
      exact toZ_norm a b _
    · simp only [QT.toQ_im, QT.ofInt, ZT.toZ_natLit, Nat.cast_zero]
      exact (im_star_mul_self a b _).symm
  have h1 : Γ ⊢[PRAAx] QT.eqFm
      (QT.mul a b (QT.ofInt (norm a b (QMat.det a b B))) (x i))
      (QT.mul a b (QT.ofInt (norm a b (QMat.det a b B))) QT.zero) := by
    refine QT.derive a b ?_
    simp only [QT.toQ_mul, QT.toQ_zero, MulZeroClass.mul_zero, hn]
    rw [_root_.mul_assoc, hd, MulZeroClass.mul_zero]
  exact cancel_order a b (fun _ _ hxy => cancel_int hc (.inl hN) hxy) h1

/-- **Positive definiteness of a Gram form**, over the order `ω² − ω + D = 0` with `D = D' + 1`: if
`N(det B)` is a positive natural number and `xᴴ (Bᴴ B) x = 0`, then `x = 0`. -/
theorem gram_positive_definite (D' : PTm n) (B : QMat k n) (x : QVec k n) {c d : PTm n}
    (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm (cmA D') cmB (QMat.det (cmA D') cmB B)) (ZT.ofNat c))
    (h : Γ ⊢[PRAAx] QT.eqFm
      (hnorm (cmA D') cmB (QMat.mul (cmA D') cmB (QMat.conjTranspose cmB B) B) x) QT.zero)
    (i : Fin k) : Γ ⊢[PRAAx] QT.eqFm (x i) QT.zero :=
  kernel_zero (cmA D') cmB B x hc hN (hnorm_gram_eq_zero D' B x h) i

#print axioms kernel_zero
#print axioms gram_positive_definite

end LeanProofs.IPRA.Algebra.GramNonsingular
