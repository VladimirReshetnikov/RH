import IPRADerivations.Algebra.NormPositive
import IPRADerivations.Algebra.TraceForm

/-!
# Gram forms over the order of an imaginary quadratic field are positive semidefinite

A vector over the order `ω² = a + b ω` is a tuple of pairs of integer terms (`QVec`). For a matrix `G`
and a vector `x`, `hnorm G x = xᴴ G x = ∑_{i,j} conj(x_i) · G_ij · x_j`.

* `gram_hnorm`: for a Gram matrix `G = Bᴴ B`, `xᴴ G x = ∑_i N((B x)_i)`, the sum of the norms of the
  coordinates of `B x`; in particular it is a rational integer.
* `zle_add_nonneg`, `zle_sumFin_nonneg`: sums of nonnegative integer terms are nonnegative.
* `gram_hnorm_nonneg`: over the order `ω² − ω + D = 0`, `D = D' + 1`, that integer is `≥ 0`.

So a Hermitian form given by a Gram matrix `Bᴴ B` is positive semidefinite over the order of an
imaginary quadratic field: the higher-rank statement behind "definite" in the proof plan, from the
rank-one case `Algebra/NormPositive.norm_nonneg`. Definiteness (`xᴴ G x = 0` only if `B x = 0`) is
not treated here.

Over a commutative ring with an involution: `dot_gram`, `star x ⬝ ((Bᴴ B) x) = star (B x) ⬝ (B x)`.

The rank `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.GramPositive

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.TraceForm (re_sum im_sum)

/-! ## Over a commutative ring with an involution -/

theorem dot_gram {S : Type*} [CommRing S] [StarRing S] {ι : Type*} [Fintype ι]
    (B : Matrix ι ι S) (x : ι → S) :
    star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-! ## Vectors over the order -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- Vectors of length `k` over the order. -/
abbrev QVec (k n : ℕ) := Fin k → QT n

/-- The evaluated vector. -/
def toQv (Γ : List (Fm PTm n)) (a b : ZT n) (x : QVec k n) : Fin k → QT.Ring Γ a b :=
  fun i => QT.toQ Γ a b (x i)

/-- `B x`. -/
def mulVec (B : QMat k n) (x : QVec k n) : QVec k n :=
  fun i => QT.sumFin fun j => QT.mul a b (B i j) (x j)

/-- `xᴴ G x`. -/
def hnorm (G : QMat k n) (x : QVec k n) : QT n :=
  QT.sumFin fun i => QT.mul a b (QT.conj b (x i)) (mulVec a b G x i)

theorem toQ_mulVec (B : QMat k n) (x : QVec k n) :
    toQv Γ a b (mulVec a b B x) = QMat.toQ Γ a b B *ᵥ toQv Γ a b x := by
  funext i
  simp [toQv, mulVec, Matrix.mulVec, dotProduct]

theorem toQ_hnorm (G : QMat k n) (x : QVec k n) :
    QT.toQ Γ a b (hnorm a b G x) =
      star (toQv Γ a b x) ⬝ᵥ (QMat.toQ Γ a b G *ᵥ toQv Γ a b x) := by
  rw [← toQ_mulVec]
  simp [hnorm, toQv, dotProduct]

/-- The norm of an element of the order, read in the ring of terms. -/
theorem toZ_norm (w : QT n) :
    ZT.toZ Γ (norm a b w) = (star (QT.toQ Γ a b w) * QT.toQ Γ a b w).re := by
  simp only [norm, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QT.toQ_re, QT.toQ_im]
  ring

theorem im_star_mul_self (w : QT n) :
    (star (QT.toQ Γ a b w) * QT.toQ Γ a b w).im = 0 := by
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
    QT.toQ_re, QT.toQ_im]
  ring

/-- **The norm of a vector in a Gram form is a sum of norms**:
`xᴴ (Bᴴ B) x = ∑_i N((B x)_i)`. -/
theorem gram_hnorm (B : QMat k n) (x : QVec k n) :
    Γ ⊢[PRAAx] QT.eqFm (hnorm a b (QMat.mul a b (QMat.conjTranspose b B) B) x)
      (QT.ofInt (ZT.sumFin fun i => norm a b (mulVec a b B x i))) := by
  refine QT.derive a b ?_
  rw [toQ_hnorm, QMat.toQ_mul, QMat.toQ_conjTranspose, dot_gram, ← toQ_mulVec]
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [dotProduct, Pi.star_apply, re_sum, QT.toQ_re, QT.ofInt, ZT.toZ_sumFin, toZ_norm]
    rfl
  · simp only [dotProduct, Pi.star_apply, im_sum, QT.toQ_im, QT.ofInt, ZT.toZ_natLit,
      Nat.cast_zero]
    exact Finset.sum_eq_zero fun i _ => im_star_mul_self a b _

/-! ## Sums of nonnegative integer terms -/

theorem zle_add_nonneg {u v : ZT n} (hu : Γ ⊢[PRAAx] zle (ZT.natLit 0) u)
    (hv : Γ ⊢[PRAAx] zle (ZT.natLit 0) v) : Γ ⊢[PRAAx] zle (ZT.natLit 0) (u + v) := by
  have eu := zle_toZ hu
  have ev := zle_toZ hv
  refine zle_of_toZ
    (monus (u.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + u.neg) +
      monus (v.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + v.neg)) ?_
  ipra_lc eu + ev

theorem zle_sumFin_nonneg : {k : ℕ} → (f : Fin k → ZT n) →
    (∀ i, Γ ⊢[PRAAx] zle (ZT.natLit 0) (f i)) → (Γ ⊢[PRAAx] zle (ZT.natLit 0) (ZT.sumFin f))
  | 0, _, _ => le_refl _
  | _ + 1, f, h => zle_add_nonneg (h 0) (zle_sumFin_nonneg (fun i => f i.succ) fun i => h i.succ)

/-- **Gram forms over the order of an imaginary quadratic field are positive semidefinite**:
the integer `xᴴ (Bᴴ B) x = ∑_i N((B x)_i)` is `≥ 0`. -/
theorem gram_hnorm_nonneg (D' : PTm n) (B : QMat k n) (x : QVec k n) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0)
      (ZT.sumFin fun i => norm (cmA D') cmB (mulVec (cmA D') cmB B x i)) :=
  zle_sumFin_nonneg _ fun _ => norm_nonneg D' _

#print axioms gram_hnorm
#print axioms gram_hnorm_nonneg

end LeanProofs.IPRA.Algebra.GramPositive
