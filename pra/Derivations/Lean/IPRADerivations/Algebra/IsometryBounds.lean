import IPRADerivations.Algebra.GramBounds

/-!
# An isometry into a Gram lattice has bounded entries

Let `F` be an isometry from `G` to `G'` (`Fᴴ G' F = G`) for matrices over the order `ω² = a + b ω`.

* `isometry_column_norm`: the norm of the `j`-th column of `F` in the form `G'` is the diagonal entry
  `G_jj`: `hnorm G' (col F j) = G_jj`.
* `isometry_entry_bounds`: if `G' = B'ᴴ B'` over the order `ω² − ω + D = 0`, `D = D' + 1`, then every
  entry `y = re + im · ω` of the `j`-th column of `B' F` satisfies

      (2 re + im)² ≤ 4 · Re G_jj,     (4D' + 3) · im² ≤ 4 · Re G_jj.

So the isometries from a lattice with Gram matrix `G` into a lattice with Gram matrix `B'ᴴ B'` lie in an
explicit box given by the diagonal of `G`. This is the coverage statement for a search over
isometries (in particular over automorphisms, where it gives finiteness of the automorphism group of
a definite lattice presented as `B'ᴴ B'`).

Also `zle_of_eq_right` (replace the right side of an integer inequality by an equal term) and, over a
commutative ring with an involution, `entry_eq_dot` (`(Fᴴ G F)_jj` as the form of the `j`-th column).

The rank `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.IsometryBounds

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.GramPositive
open LeanProofs.IPRA.Algebra.GramBounds

/-- The diagonal entry `(Fᴴ G F)_jj` is the value of the form `G` at the `j`-th column of `F`. -/
theorem entry_eq_dot {S : Type*} [CommRing S] [StarRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : Matrix ι ι S) (j : ι) :
    (Fᴴ * G * F) j j = star (fun i => F i j) ⬝ᵥ (G *ᵥ fun i => F i j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {k n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace the right side of an integer inequality by an equal term. -/
theorem zle_of_eq_right {u v w : ZT n} (h : Γ ⊢[PRAAx] zle u v) (e : Γ ⊢[PRAAx] ZT.eq v w) :
    Γ ⊢[PRAAx] zle u w := by
  have ev := zle_toZ h
  refine zle_of_toZ (monus (v.pos + u.neg) (u.pos + v.neg)) ?_
  ipra_lc ev + ZT.toZ_eq e

/-- The `j`-th column of a matrix, as a vector. -/
def col (F : QMat k n) (j : Fin k) : QVec k n := fun i => F i j

/-- **The columns of an isometry have the norms of the source basis**:
if `Fᴴ G' F = G` then `hnorm G' (col F j) = G_jj`. -/
theorem isometry_column_norm (a b : ZT n) (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G)
    (j : Fin k) : Γ ⊢[PRAAx] QT.eqFm (hnorm a b G' (col F j)) (G j j) := by
  refine QT.derive a b ?_
  have e := QMat.toQ_of_eqFm a b h
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at e
  have ej : ((QMat.toQ Γ a b F)ᴴ * QMat.toQ Γ a b G' * QMat.toQ Γ a b F) j j =
      QT.toQ Γ a b (G j j) := congrFun (congrFun e j) j
  calc QT.toQ Γ a b (hnorm a b G' (col F j))
      = star (toQv Γ a b (col F j)) ⬝ᵥ (QMat.toQ Γ a b G' *ᵥ toQv Γ a b (col F j)) :=
        toQ_hnorm a b G' (col F j)
    _ = ((QMat.toQ Γ a b F)ᴴ * QMat.toQ Γ a b G' * QMat.toQ Γ a b F) j j :=
        (entry_eq_dot (QMat.toQ Γ a b F) (QMat.toQ Γ a b G') j).symm
    _ = QT.toQ Γ a b (G j j) := ej

/-- **The entries of an isometry into a Gram lattice are bounded by the diagonal of the source
form.** -/
theorem isometry_entry_bounds (D' : PTm n) (G B' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul (cmA D') cmB
        (QMat.mul (cmA D') cmB (QMat.conjTranspose cmB F)
          (QMat.mul (cmA D') cmB (QMat.conjTranspose cmB B') B')) F) G)
    (i j : Fin k) :
    (Γ ⊢[PRAAx] zle
      (ZT.sq (ZT.natLit 2 * (mulVec (cmA D') cmB B' (col F j) i).re +
        (mulVec (cmA D') cmB B' (col F j) i).im))
      (ZT.natLit 4 * (G j j).re)) ∧
    (Γ ⊢[PRAAx] zle
      (ZT.ofNat (succ (num 4 * D' + num 2)) * ZT.sq (mulVec (cmA D') cmB B' (col F j) i).im)
      (ZT.natLit 4 * (G j j).re)) := by
  have g1 := (gram_hnorm (Γ := Γ) (cmA D') cmB B' (col F j)).andE₁
  have g2 := (isometry_column_norm (cmA D') cmB G _ F h j).andE₁
  have e : Γ ⊢[PRAAx] ZT.eq
      (ZT.natLit 4 *
        ZT.sumFin fun l => norm (cmA D') cmB (mulVec (cmA D') cmB B' (col F j) l))
      (ZT.natLit 4 * (G j j).re) := by
    ipra_lc [QT.ofInt] -4 * ZT.toZ_eq g1 + 4 * ZT.toZ_eq g2
  have bd := gram_coordinate_bounds (Γ := Γ) D' B' (col F j) i
  exact ⟨zle_of_eq_right bd.1 e, zle_of_eq_right bd.2 e⟩

#print axioms isometry_column_norm
#print axioms isometry_entry_bounds

end LeanProofs.IPRA.Algebra.IsometryBounds
