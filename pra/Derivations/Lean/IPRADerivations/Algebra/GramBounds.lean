import IPRADerivations.Algebra.GramPositive

/-!
# Vectors of bounded norm in a Gram form have bounded image coordinates

For a Gram matrix `G = Bᴴ B` over the order `ω² − ω + D = 0`, `D = D' + 1`, and a vector `x`, write
`y = B x` and `S = xᴴ G x = ∑_j N(y_j)` (`Algebra/GramPositive.gram_hnorm`). Then for every coordinate
`y_i = re + im · ω`:

    (2 re + im)² ≤ 4 S,      (4D' + 3) · im² ≤ 4 S          (`gram_coordinate_bounds`).

So the coordinates of `B x` lie in an explicit box determined by the norm of `x`: there are finitely
many vectors of a given norm in the image, with an explicit search range. This is the coverage
statement behind enumerating the vectors of a shell of a definite lattice.

Ingredients:

* `sq_le_four_norm`, `im_sq_le_four_norm`: the two bounds for one element, each read off
  `4 N(z) = (2 re + im)² + (4D' + 3) · im²` with the other square as the natural witness;
* `zle_trans'`, `zle_add_right`, `zle_add_left`, `zle_mul_four`: transitivity of the integer order,
  adding a nonnegative term, and scaling by `4`;
* `term_le_sumFin`: a term of a sum of nonnegative integer terms is at most the sum.

Not done: the bound for `x` itself (through `adj B`), and counting the points of the box.
-/

namespace LeanProofs.IPRA.Algebra.GramBounds

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.GramPositive
open LeanProofs.IPRA.Probability.Variance (ad)

variable {k n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The integer order -/

theorem zle_trans' {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] zle u v) (h₂ : Γ ⊢[PRAAx] zle v w) :
    Γ ⊢[PRAAx] zle u w := by
  have e₁ := zle_toZ h₁
  have e₂ := zle_toZ h₂
  refine zle_of_toZ (monus (v.pos + u.neg) (u.pos + v.neg) + monus (w.pos + v.neg) (v.pos + w.neg)) ?_
  ipra_lc e₁ + e₂

theorem zle_add_right {u v : ZT n} (hv : Γ ⊢[PRAAx] zle (ZT.natLit 0) v) :
    Γ ⊢[PRAAx] zle u (u + v) := by
  have ev := zle_toZ hv
  refine zle_of_toZ (monus (v.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + v.neg)) ?_
  ipra_lc ev

theorem zle_add_left {u v : ZT n} (hu : Γ ⊢[PRAAx] zle (ZT.natLit 0) u) :
    Γ ⊢[PRAAx] zle v (u + v) := by
  have eu := zle_toZ hu
  refine zle_of_toZ (monus (u.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + u.neg)) ?_
  ipra_lc eu

theorem zle_mul_four {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] zle (ZT.natLit 4 * u) (ZT.natLit 4 * v) := by
  have e := zle_toZ h
  refine zle_of_toZ (num 4 * monus (v.pos + u.neg) (u.pos + v.neg)) ?_
  ipra_lc 4 * e

/-- A term of a sum of nonnegative integer terms is at most the sum. -/
theorem term_le_sumFin : {k : ℕ} → (f : Fin k → ZT n) →
    (∀ j, Γ ⊢[PRAAx] zle (ZT.natLit 0) (f j)) → ∀ i, (Γ ⊢[PRAAx] zle (f i) (ZT.sumFin f))
  | 0, _, _, i => i.elim0
  | _ + 1, f, hpos, i => by
    have hs := zle_sumFin_nonneg (fun j => f j.succ) fun j => hpos j.succ
    refine Fin.cases ?_ (fun j => ?_) i
    · exact zle_add_right hs
    · exact zle_trans' (term_le_sumFin (fun j => f j.succ) (fun j => hpos j.succ) j)
        (zle_add_left (hpos 0))

/-! ## One element of the order -/

/-- `(2 re + im)² ≤ 4 N(z)`. -/
theorem sq_le_four_norm (D' : PTm n) (z : QT n) :
    Γ ⊢[PRAAx] zle (ZT.sq (ZT.natLit 2 * z.re + z.im)) (ZT.natLit 4 * norm (cmA D') cmB z) := by
  refine zle_of_toZ
    (succ (num 4 * D' + num 2) * (ad z.im.pos z.im.neg * ad z.im.pos z.im.neg)) ?_
  ipra_lc -ZT.toZ_eq (four_norm (Γ := Γ) D' z) -
    (4 * Groth.ι (Q.mk Γ D') + 3) * sq_nat (Γ := Γ) z.im

/-- `(4D' + 3) · im² ≤ 4 N(z)`. -/
theorem im_sq_le_four_norm (D' : PTm n) (z : QT n) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (succ (num 4 * D' + num 2)) * ZT.sq z.im)
      (ZT.natLit 4 * norm (cmA D') cmB z) := by
  refine zle_of_toZ
    (ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg *
      ad (ZT.natLit 2 * z.re + z.im).pos (ZT.natLit 2 * z.re + z.im).neg) ?_
  ipra_lc -ZT.toZ_eq (four_norm (Γ := Γ) D' z) - sq_nat (Γ := Γ) (ZT.natLit 2 * z.re + z.im)

/-! ## The coordinates of `B x` -/

/-- **The coordinates of `B x` are bounded by the norm of `x`**: with `y = B x` and
`S = ∑_j N(y_j) = xᴴ (Bᴴ B) x`, `(2 re y_i + im y_i)² ≤ 4 S` and `(4D' + 3) (im y_i)² ≤ 4 S`. -/
theorem gram_coordinate_bounds (D' : PTm n) (B : QMat k n) (x : QVec k n) (i : Fin k) :
    (Γ ⊢[PRAAx] zle
      (ZT.sq (ZT.natLit 2 * (mulVec (cmA D') cmB B x i).re + (mulVec (cmA D') cmB B x i).im))
      (ZT.natLit 4 * ZT.sumFin fun j => norm (cmA D') cmB (mulVec (cmA D') cmB B x j))) ∧
    (Γ ⊢[PRAAx] zle
      (ZT.ofNat (succ (num 4 * D' + num 2)) * ZT.sq (mulVec (cmA D') cmB B x i).im)
      (ZT.natLit 4 * ZT.sumFin fun j => norm (cmA D') cmB (mulVec (cmA D') cmB B x j))) := by
  have ht := zle_mul_four (Γ := Γ)
    (term_le_sumFin (fun j => norm (cmA D') cmB (mulVec (cmA D') cmB B x j))
      (fun _ => norm_nonneg D' _) i)
  exact ⟨zle_trans' (sq_le_four_norm D' _) ht, zle_trans' (im_sq_le_four_norm D' _) ht⟩

#print axioms term_le_sumFin
#print axioms gram_coordinate_bounds

end LeanProofs.IPRA.Algebra.GramBounds
