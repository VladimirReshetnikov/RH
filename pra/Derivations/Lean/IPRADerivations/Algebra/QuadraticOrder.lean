import IPRADerivations.Algebra.IsometryNewtonStep
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices over a quadratic order, as pairs of integer terms

An element `re + im · ω` of the order with `ω² = a + b · ω` is a pair of integer terms (`QT`), with
`a`, `b` integer terms. `QT.toQ` sends it to Mathlib's `QuadraticAlgebra R a b` over the ring
`R = Groth (Q Γ)` of terms modulo provable equality; sums, products, the conjugation
`re + im · ω ↦ (re + b · im) − im · ω`, and for `k × k` matrices (`QMat`) the product, the conjugate
transpose, the determinant (Laplace expansion) and the adjugate (cofactors) are explicit terms that
`toQ` maps to the corresponding Mathlib operations.

A matrix equation `M = N` is the iPRA formula `QMat.eqFm M N`, the conjunction of the `2 k²` integer
equations between real and imaginary parts of the entries. `QMat.derive` derives it from the
equality of the evaluated Mathlib matrices, and `QMat.toQ_of_eqFm` goes back. So an identity for
matrices over a commutative ring with an involution can be proved once with Mathlib and read as an
iPRA derivation about Hermitian matrices over the order. This is the layer of `Core/LinearAlgebra`
one step up.

For `a = −D`, `b = 1` the order is `ℤ[ω]`, `ω² − ω + D = 0`, of discriminant `1 − 4D`: the order of
`DiophantineNumberTheory/BinaryQuadraticForms`, and the conjugation is `ω ↦ 1 − ω`.

The size `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open Matrix
open LeanProofs.IPRA.Algebra.IsometryNewtonStep (conjFin_elim)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `re + im · ω`, an element of a quadratic order with integer-term coordinates. -/
structure QT (n : ℕ) where
  re : ZT n
  im : ZT n

namespace QT

/-- The quadratic order `ω² = a + b ω` over the ring of terms. -/
abbrev Ring (Γ : List (Fm PTm n)) (a b : ZT n) :=
  QuadraticAlgebra (Groth (Q Γ)) (ZT.toZ Γ a) (ZT.toZ Γ b)

def toQ (Γ : List (Fm PTm n)) (a b : ZT n) (z : QT n) : Ring Γ a b :=
  ⟨ZT.toZ Γ z.re, ZT.toZ Γ z.im⟩

def zero : QT n := ⟨ZT.natLit 0, ZT.natLit 0⟩
def one : QT n := ⟨ZT.natLit 1, ZT.natLit 0⟩
/-- An integer as an element of the order. -/
def ofInt (c : ZT n) : QT n := ⟨c, ZT.natLit 0⟩
def add (z w : QT n) : QT n := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QT n) : QT n := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QT n) : QT n := ⟨-z.re, -z.im⟩
/-- The product, with `ω² = a + b ω`. -/
def mul (a b : ZT n) (z w : QT n) : QT n :=
  ⟨z.re * w.re + a * z.im * w.im, z.re * w.im + z.im * w.re + b * z.im * w.im⟩
/-- The conjugate `(re + b · im) − im · ω`. -/
def conj (b : ZT n) (z : QT n) : QT n := ⟨z.re + b * z.im, -z.im⟩

/-- Equality of two elements, as two integer equations. -/
def eqFm (z w : QT n) : Fm PTm n := Fm.and (ZT.eq z.re w.re) (ZT.eq z.im w.im)

variable (a b : ZT n)

@[simp] theorem toQ_re (z : QT n) : (toQ Γ a b z).re = ZT.toZ Γ z.re := rfl
@[simp] theorem toQ_im (z : QT n) : (toQ Γ a b z).im = ZT.toZ Γ z.im := rfl

@[simp] theorem toQ_zero : toQ Γ a b zero = 0 := by
  ext <;> simp [zero]
@[simp] theorem toQ_one : toQ Γ a b one = 1 := by
  ext <;> simp [one, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[simp] theorem toQ_add (z w : QT n) : toQ Γ a b (add z w) = toQ Γ a b z + toQ Γ a b w := by
  ext <;> simp [add]
@[simp] theorem toQ_sub (z w : QT n) : toQ Γ a b (sub z w) = toQ Γ a b z - toQ Γ a b w := by
  ext <;> simp [sub]
@[simp] theorem toQ_neg (z : QT n) : toQ Γ a b (neg z) = -toQ Γ a b z := by
  ext <;> simp [neg]
@[simp] theorem toQ_mul (z w : QT n) : toQ Γ a b (mul a b z w) = toQ Γ a b z * toQ Γ a b w := by
  ext <;> simp [mul]
@[simp] theorem toQ_conj (z : QT n) : toQ Γ a b (conj b z) = star (toQ Γ a b z) := by
  ext <;> simp [conj]
@[simp] theorem toQ_ofInt_natLit (m : ℕ) : toQ Γ a b (ofInt (ZT.natLit m)) = (m : Ring Γ a b) := by
  ext <;> simp [ofInt, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]

theorem derive {z w : QT n} (h : toQ Γ a b z = toQ Γ a b w) : Γ ⊢[PRAAx] eqFm z w :=
  .andI (ZT.derive (congrArg QuadraticAlgebra.re h)) (ZT.derive (congrArg QuadraticAlgebra.im h))

theorem toQ_eq {z w : QT n} (h : Γ ⊢[PRAAx] eqFm z w) : toQ Γ a b z = toQ Γ a b w :=
  QuadraticAlgebra.ext (ZT.toZ_eq h.andE₁) (ZT.toZ_eq h.andE₂)

/-- `∑ i, f i`. -/
def sumFin : {k : ℕ} → (Fin k → QT n) → QT n
  | 0, _ => zero
  | k + 1, f => add (f 0) (sumFin fun i : Fin k => f i.succ)

@[simp] theorem toQ_sumFin : {k : ℕ} → (f : Fin k → QT n) →
    toQ Γ a b (sumFin f) = ∑ i, toQ Γ a b (f i)
  | 0, f => by simp [sumFin]
  | k + 1, f => by rw [sumFin, toQ_add, toQ_sumFin, Fin.sum_univ_succ]

/-- `(-1)ʲ x`. -/
def signPow (j : ℕ) (x : QT n) : QT n := if Even j then x else neg x

@[simp] theorem toQ_signPow (j : ℕ) (x : QT n) :
    toQ Γ a b (signPow j x) = (-1) ^ j * toQ Γ a b x := by
  unfold signPow
  split_ifs with h
  · simp [h.neg_one_pow]
  · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow]

end QT

/-- `k × k` matrices over the quadratic order. -/
abbrev QMat (k n : ℕ) := Fin k → Fin k → QT n

namespace QMat

variable {k : ℕ}

def toQ (Γ : List (Fm PTm n)) (a b : ZT n) (M : QMat k n) : Matrix (Fin k) (Fin k) (QT.Ring Γ a b) :=
  Matrix.of fun i j => QT.toQ Γ a b (M i j)

def add (M N : QMat k n) : QMat k n := fun i j => QT.add (M i j) (N i j)
def sub (M N : QMat k n) : QMat k n := fun i j => QT.sub (M i j) (N i j)
/-- Multiplication of every entry by an element of the order. -/
def smul (a b : ZT n) (c : QT n) (M : QMat k n) : QMat k n := fun i j => QT.mul a b c (M i j)
def mul (a b : ZT n) (M N : QMat k n) : QMat k n :=
  fun i j => QT.sumFin fun l => QT.mul a b (M i l) (N l j)
def conjTranspose (b : ZT n) (M : QMat k n) : QMat k n := fun i j => QT.conj b (M j i)
def one : QMat k n := fun i j => if i = j then QT.one else QT.zero

/-- The determinant, by Laplace expansion along the first row. -/
def det (a b : ZT n) : {k : ℕ} → QMat k n → QT n
  | 0, _ => QT.one
  | _ + 1, M => QT.sumFin fun j =>
      QT.signPow j (QT.mul a b (M 0 j) (det a b fun p q => M p.succ (j.succAbove q)))

/-- The adjugate (transposed cofactor matrix). -/
def adj (a b : ZT n) : {k : ℕ} → QMat k n → QMat k n
  | 0, _ => fun i => i.elim0
  | _ + 1, M => fun i j =>
      QT.signPow (j + i) (det a b fun p q => M (j.succAbove p) (i.succAbove q))

/-- Equality of matrices over the order, as a conjunction of integer equations. -/
def eqFm (M N : QMat k n) : Fm PTm n := conjFin fun i => conjFin fun j => QT.eqFm (M i j) (N i j)

variable (a b : ZT n)

@[simp] theorem toQ_apply (M : QMat k n) (i j : Fin k) :
    toQ Γ a b M i j = QT.toQ Γ a b (M i j) := rfl

@[simp] theorem toQ_add (M N : QMat k n) : toQ Γ a b (add M N) = toQ Γ a b M + toQ Γ a b N :=
  Matrix.ext fun i j => by simp [add]
@[simp] theorem toQ_sub (M N : QMat k n) : toQ Γ a b (sub M N) = toQ Γ a b M - toQ Γ a b N :=
  Matrix.ext fun i j => by simp [sub]
@[simp] theorem toQ_smul (c : QT n) (M : QMat k n) :
    toQ Γ a b (smul a b c M) = QT.toQ Γ a b c • toQ Γ a b M :=
  Matrix.ext fun i j => by simp [smul]
@[simp] theorem toQ_mul (M N : QMat k n) : toQ Γ a b (mul a b M N) = toQ Γ a b M * toQ Γ a b N :=
  Matrix.ext fun i j => by simp [mul, Matrix.mul_apply]
@[simp] theorem toQ_conjTranspose (M : QMat k n) :
    toQ Γ a b (conjTranspose b M) = (toQ Γ a b M)ᴴ :=
  Matrix.ext fun i j => by simp [conjTranspose, Matrix.conjTranspose_apply]
@[simp] theorem toQ_one : toQ Γ a b (one : QMat k n) = 1 :=
  Matrix.ext fun i j => by by_cases h : i = j <;> simp [one, h, Matrix.one_apply]

@[simp] theorem toQ_det : {k : ℕ} → (M : QMat k n) → QT.toQ Γ a b (det a b M) = (toQ Γ a b M).det
  | 0, M => by simp [det]
  | k + 1, M => by
    rw [det, QT.toQ_sumFin, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [QT.toQ_signPow, QT.toQ_mul, toQ_det, ← _root_.mul_assoc]
    rfl

@[simp] theorem toQ_adj : {k : ℕ} → (M : QMat k n) → toQ Γ a b (adj a b M) = (toQ Γ a b M).adjugate
  | 0, M => Matrix.ext fun i => i.elim0
  | k + 1, M => by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [toQ_apply, adj, QT.toQ_signPow, toQ_det]
    rfl

/-- An equality of the evaluated matrices gives the derived matrix equation. -/
theorem derive {M N : QMat k n} (h : toQ Γ a b M = toQ Γ a b N) : Γ ⊢[PRAAx] eqFm M N :=
  conjFin_intro fun i => conjFin_intro fun j => QT.derive a b (congrFun (congrFun h i) j)

/-- A derived matrix equation gives an equality of the evaluated matrices. -/
theorem toQ_of_eqFm {M N : QMat k n} (h : Γ ⊢[PRAAx] eqFm M N) : toQ Γ a b M = toQ Γ a b N :=
  Matrix.ext fun i j => QT.toQ_eq a b (conjFin_elim (conjFin_elim h i) j)

end QMat

#print axioms QMat.toQ_det
#print axioms QMat.toQ_adj
#print axioms QMat.derive

end LeanProofs.IPRA
