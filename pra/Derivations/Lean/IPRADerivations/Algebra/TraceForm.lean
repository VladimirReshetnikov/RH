import IPRADerivations.Algebra.QuadraticOrder
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The integer trace form of a Hermitian form over a quadratic order

A `k × k` matrix `M` over the order `ℤ[ω]`, `ω² = a + b ω`, acts on `ℤ^(2k)` in the basis
`e_1, …, e_k, ω e_1, …, ω e_k`: writing `M = Re M + ω · Im M`, its integer matrix is

    realify M = [ Re M   a · Im M        ]
                [ Im M   Re M + b · Im M ].

The form `(u, v) ↦ Tr(ū v)` on the order has Gram matrix `[2 b; b −2a]` in the basis `1, ω`, and
`traceGramT` is that matrix on each coordinate. For a Hermitian matrix `G` the integer bilinear form
`(x, y) ↦ Tr(xᴴ G y)` on `ℤ^(2k)` has the matrix

    traceForm G = traceGramT · realify G.

* `trace_form_symmetric`: if `Gᴴ = G` then `traceForm G` is symmetric;
* `trace_form_isometry`: if `Fᴴ G' F = G` then `(realify F)ᵀ · traceForm G' · realify F = traceForm G`.

So an isometry of Hermitian lattices over the order is an isometry of the integer lattices of twice
the rank with their trace forms. This is the passage from the Hermitian matrices of
`Algebra/QuadraticOrder` to the integer matrices of `Core/LinearAlgebra`; the trace form is the
integral form in which the proof plan compares definite unitary lattices. (The converse needs the
second trace form `Tr(ω · h)` as well and is not treated.)

Over a commutative ring `R`, with `S = R[ω]`:

* `blockRep_mul`: `M ↦ blockRep M` is multiplicative;
* `traceGram_mul_conjTranspose`: `J · blockRep Mᴴ = (blockRep M)ᵀ · J` for the trace Gram matrix `J`;
* `blockRep_isometry`, `traceForm_symmetric`: the two statements above for block matrices.

The size `k` is a numeral of the metatheory; the integer matrices have size `k + k`.
-/

namespace LeanProofs.IPRA.Algebra.TraceForm

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm

/-! ## Block matrices over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R] {a b : R} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real part as an additive map. -/
def reHom : QuadraticAlgebra R a b →+ R where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `ω` part as an additive map. -/
def imHom : QuadraticAlgebra R a b →+ R where
  toFun := QuadraticAlgebra.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem re_sum (f : ι → QuadraticAlgebra R a b) : (∑ l, f l).re = ∑ l, (f l).re :=
  map_sum reHom f Finset.univ

theorem im_sum (f : ι → QuadraticAlgebra R a b) : (∑ l, f l).im = ∑ l, (f l).im :=
  map_sum imHom f Finset.univ

/-- The matrix of `M` on `R^ι ⊕ ω R^ι`. -/
def blockRep (M : Matrix ι ι (QuadraticAlgebra R a b)) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks (M.map QuadraticAlgebra.re) (a • M.map QuadraticAlgebra.im)
    (M.map QuadraticAlgebra.im) (M.map QuadraticAlgebra.re + b • M.map QuadraticAlgebra.im)

/-- The Gram matrix of `(u, v) ↦ Tr(ū v)` in the basis `1, ω`, on each coordinate. -/
def traceGram (a b : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks ((2 : R) • (1 : Matrix ι ι R)) (b • (1 : Matrix ι ι R))
    (b • (1 : Matrix ι ι R)) ((-2 * a) • (1 : Matrix ι ι R))

theorem blockRep_mul (M N : Matrix ι ι (QuadraticAlgebra R a b)) :
    blockRep (M * N) = blockRep M * blockRep N := by
  ext (i | i) (j | j) <;>
    simp only [blockRep, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, re_sum, im_sum,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun l _ => ?_ <;>
    ring

theorem traceGram_mul_conjTranspose (M : Matrix ι ι (QuadraticAlgebra R a b)) :
    traceGram a b * blockRep Mᴴ = (blockRep M)ᵀ * traceGram a b := by
  simp only [traceGram, blockRep, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1 <;> ext i j <;>
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply] <;>
    ring

theorem traceGram_transpose : (traceGram a b : Matrix (ι ⊕ ι) (ι ⊕ ι) R)ᵀ = traceGram a b := by
  simp [traceGram, Matrix.fromBlocks_transpose]

/-- A Hermitian isometry is an isometry of the trace forms. -/
theorem blockRep_isometry (G G' F : Matrix ι ι (QuadraticAlgebra R a b)) (h : Fᴴ * G' * F = G) :
    (blockRep F)ᵀ * (traceGram a b * blockRep G') * blockRep F = traceGram a b * blockRep G := by
  rw [← h, blockRep_mul, blockRep_mul, ← Matrix.mul_assoc (blockRep F)ᵀ,
    ← traceGram_mul_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The trace form of a Hermitian matrix is symmetric. -/
theorem traceForm_symmetric (G : Matrix ι ι (QuadraticAlgebra R a b)) (hG : Gᴴ = G) :
    (traceGram a b * blockRep G)ᵀ = traceGram a b * blockRep G := by
  rw [Matrix.transpose_mul, traceGram_transpose, ← traceGram_mul_conjTranspose, hG]

end Ring

/-! ## Integer-term matrices -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- The integer matrix of `M` in the basis `e_1, …, e_k, ω e_1, …, ω e_k`. -/
def realify (M : QMat k n) : Mat (k + k) n := fun i j =>
  Fin.addCases
    (fun i₁ => Fin.addCases (fun j₁ => (M i₁ j₁).re) (fun j₂ => a * (M i₁ j₂).im) j)
    (fun i₂ => Fin.addCases (fun j₁ => (M i₂ j₁).im) (fun j₂ => (M i₂ j₂).re + b * (M i₂ j₂).im) j) i

/-- The Gram matrix `[2 b; b −2a]` of the trace pairing of the order, on each coordinate. -/
def traceGramT : Mat (k + k) n := fun i j =>
  Fin.addCases
    (fun i₁ => Fin.addCases (fun j₁ => if i₁ = j₁ then ZT.natLit 2 else ZT.natLit 0)
      (fun j₂ => if i₁ = j₂ then b else ZT.natLit 0) j)
    (fun i₂ => Fin.addCases (fun j₁ => if i₂ = j₁ then b else ZT.natLit 0)
      (fun j₂ => if i₂ = j₂ then -(ZT.natLit 2 * a) else ZT.natLit 0) j) i

/-- The integer matrix of `(x, y) ↦ Tr(xᴴ G y)`. -/
def traceForm (G : QMat k n) : Mat (k + k) n := Mat.mul (traceGramT a b) (realify a b G)

/-- Unfold an entry of a reindexed block matrix at a split index. -/
local macro "block_entry" : tactic =>
  `(tactic| simp only [realify, traceGramT, Mat.toZ_apply, Fin.addCases_left, Fin.addCases_right,
      Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, blockRep, traceGram, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂])

theorem toZ_realify (M : QMat k n) :
    Mat.toZ Γ (realify a b M) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (blockRep (QMat.toQ Γ a b M)) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => block_entry; simp
    | right j => block_entry; simp
  | right i =>
    induction j using Fin.addCases with
    | left j => block_entry; simp
    | right j => block_entry; simp

theorem toZ_traceGramT :
    Mat.toZ Γ (traceGramT (k := k) a b) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (traceGram (ι := Fin k) (ZT.toZ Γ a) (ZT.toZ Γ b)) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => block_entry; by_cases h : i = j <;> simp [h]
    | right j => block_entry; by_cases h : i = j <;> simp [h]
  | right i =>
    induction j using Fin.addCases with
    | left j => block_entry; by_cases h : i = j <;> simp [h]
    | right j => block_entry; by_cases h : i = j <;> simp [h]

/-- **A Hermitian isometry is an isometry of the integer trace forms.** If `Fᴴ G' F = G` over the
order, then `(realify F)ᵀ · traceForm G' · realify F = traceForm G` over the integers. -/
theorem trace_form_isometry (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G) :
    Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (realify a b F)) (traceForm a b G')) (realify a b F))
      (traceForm a b G) := by
  refine Mat.derive ?_
  have h' := QMat.toQ_of_eqFm a b h
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at h'
  have key := blockRep_isometry _ _ _ h'
  simp only [traceForm, Mat.toZ_mul, Mat.toZ_transpose, toZ_realify, toZ_traceGramT,
    Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  rw [key]

/-- **The trace form of a Hermitian matrix is symmetric.** -/
theorem trace_form_symmetric (G : QMat k n)
    (hG : Γ ⊢[PRAAx] QMat.eqFm (QMat.conjTranspose b G) G) :
    Γ ⊢[PRAAx] Mat.eqFm (Mat.transpose (traceForm a b G)) (traceForm a b G) := by
  refine Mat.derive ?_
  have h' := QMat.toQ_of_eqFm a b hG
  simp only [QMat.toQ_conjTranspose] at h'
  have key := traceForm_symmetric _ h'
  simp only [traceForm, Mat.toZ_mul, Mat.toZ_transpose, toZ_realify, toZ_traceGramT,
    Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  rw [key]

#print axioms blockRep_mul
#print axioms trace_form_isometry
#print axioms trace_form_symmetric

end LeanProofs.IPRA.Algebra.TraceForm
