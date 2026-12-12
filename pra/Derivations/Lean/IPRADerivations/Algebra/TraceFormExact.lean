import IPRADerivations.Algebra.TraceForm
import IPRADerivations.Core.Gcd
import IPRADerivations.Core.LinearCombination

/-!
# Cancelling the discriminant: Hermitian isometries are exactly the isometries of the trace form

`Algebra/TraceForm.isometry_of_trace_form` recovers `disc · (Fᴴ G' F) = disc · G` from an isometry of the
integer trace forms, with `disc = 4a + b²`. The ring of terms modulo provable equality is only a
commutative ring, so the factor cannot be removed there; it is removed in the calculus.

* `cancel_nat`: `c · u = c · v` for integer terms and a positive natural term `c` gives `u = v`. The
  integer equation unfolds to `c · (u⁺ + v⁻) = c · (v⁺ + u⁻)` between natural terms, where
  `Core/Gcd.mul_eq_cancel_at` applies.
* `cancel_int`: the same for a factor that is a positive natural number or its negative.
* `cancel_order`, `cancel_matrix`: the same for elements of a quadratic order and for matrices over it.
* `isometry_of_trace_form_exact`: if the discriminant of the order is `±c` with `c` positive, then
  `(realify F)ᵀ · traceForm G' · realify F = traceForm G` gives `Fᴴ G' F = G`.
* `cm_disc`, `cm_isometry_of_trace_form`: the order `ω² − ω + D = 0` with `D = D' + 1 ≥ 1`
  (`a = −D`, `b = 1`) has discriminant `−(4D' + 3)`, so for the order of an imaginary quadratic field
  a map that is linear over the order and preserves the integer trace form is a Hermitian isometry.

With `Algebra/TraceForm.trace_form_isometry` this is an equivalence: over the CM order, Hermitian
isometries are exactly the maps of the form `realify F` that preserve the trace form.
-/

namespace LeanProofs.IPRA.Algebra.TraceFormExact

open_ipra
open LeanProofs.IPRA.Algebra.TraceForm
open LeanProofs.IPRA.Algebra.IsometryNewtonStep (conjFin_elim)

variable {k n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Cancellation of an integer factor -/

/-- Cancel a positive natural factor in an integer equation. -/
theorem cancel_nat {u v : ZT n} {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat c * u) (ZT.ofNat c * v)) : Γ ⊢[PRAAx] ZT.eq u v := by
  have h0 : Γ ⊢[PRAAx] (c * u.pos + zero * u.neg) + (c * v.neg + zero * v.pos) ≐
      (c * v.pos + zero * v.neg) + (c * u.neg + zero * u.pos) := h
  have h1 : Γ ⊢[PRAAx] c * (u.pos + v.neg) ≐ c * (v.pos + u.neg) := by
    ipra_lc natEq h0
  exact mul_eq_cancel_at hc h1

/-- Cancel a factor that is a positive natural number or its negative. -/
theorem cancel_int {e u v : ZT n} {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (he : (Γ ⊢[PRAAx] ZT.eq e (ZT.ofNat c)) ∨ (Γ ⊢[PRAAx] ZT.eq e (-ZT.ofNat c)))
    (h : Γ ⊢[PRAAx] ZT.eq (e * u) (e * v)) : Γ ⊢[PRAAx] ZT.eq u v := by
  refine cancel_nat hc ?_
  rcases he with he | he
  · ipra_lc ZT.toZ_eq h + (ZT.toZ Γ v - ZT.toZ Γ u) * ZT.toZ_eq he
  · ipra_lc -ZT.toZ_eq h + (ZT.toZ Γ u - ZT.toZ Γ v) * ZT.toZ_eq he

variable (a b : ZT n)

/-- Cancel an integer factor of an element of the order. -/
theorem cancel_order {e : ZT n} {z w : QT n}
    (hcan : ∀ x y : ZT n, (Γ ⊢[PRAAx] ZT.eq (e * x) (e * y)) → (Γ ⊢[PRAAx] ZT.eq x y))
    (h : Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (QT.ofInt e) z) (QT.mul a b (QT.ofInt e) w)) :
    Γ ⊢[PRAAx] QT.eqFm z w := by
  refine .andI (hcan _ _ ?_) (hcan _ _ ?_)
  · ipra_lc [QT.mul, QT.ofInt] ZT.toZ_eq h.andE₁
  · ipra_lc [QT.mul, QT.ofInt] ZT.toZ_eq h.andE₂

/-- Cancel an integer factor of a matrix over the order. -/
theorem cancel_matrix {e : ZT n} {X Y : QMat k n}
    (hcan : ∀ x y : ZT n, (Γ ⊢[PRAAx] ZT.eq (e * x) (e * y)) → (Γ ⊢[PRAAx] ZT.eq x y))
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.smul a b (QT.ofInt e) X) (QMat.smul a b (QT.ofInt e) Y)) :
    Γ ⊢[PRAAx] QMat.eqFm X Y :=
  conjFin_intro fun i => conjFin_intro fun j =>
    cancel_order a b hcan (conjFin_elim (conjFin_elim h i) j)

/-! ## The exact converse -/

/-- **An isometry of the trace forms that is linear over the order is a Hermitian isometry**, when
the discriminant of the order is `±c` for a positive natural term `c`. -/
theorem isometry_of_trace_form_exact (G G' F : QMat k n) {c d : PTm n}
    (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (hdisc : (Γ ⊢[PRAAx] ZT.eq (disc a b) (ZT.ofNat c)) ∨
      (Γ ⊢[PRAAx] ZT.eq (disc a b) (-ZT.ofNat c)))
    (h : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (realify a b F)) (traceForm a b G')) (realify a b F))
      (traceForm a b G)) :
    Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G :=
  cancel_matrix a b (fun _ _ hxy => cancel_int hc hdisc hxy) (isometry_of_trace_form a b G G' F h)

/-- The order `ω² − ω + (D' + 1) = 0` has discriminant `−(4D' + 3)`. -/
theorem cm_disc (D' : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (disc (-ZT.ofNat (succ D')) (ZT.natLit 1))
      (-ZT.ofNat (succ (num 4 * D' + num 2))) := by
  ipra_lc [disc]

/-- **Over the order of an imaginary quadratic field**, `ω² − ω + D = 0` with `D = D' + 1`, a map that
is linear over the order and preserves the integer trace form is a Hermitian isometry. -/
theorem cm_isometry_of_trace_form (D' : PTm n) (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (realify (-ZT.ofNat (succ D')) (ZT.natLit 1) F))
        (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G'))
        (realify (-ZT.ofNat (succ D')) (ZT.natLit 1) F))
      (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G)) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1)
        (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1) (QMat.conjTranspose (ZT.natLit 1) F) G') F) G :=
  isometry_of_trace_form_exact _ _ G G' F (.eqRefl _) (.inr (cm_disc D')) h

#print axioms cancel_int
#print axioms isometry_of_trace_form_exact
#print axioms cm_isometry_of_trace_form

end LeanProofs.IPRA.Algebra.TraceFormExact
