import IPRADerivations.Algebra.TraceFormExact

/-!
# Integer matrices that are linear over a quadratic order

In the basis `e_1, …, e_k, ω e_1, …, ω e_k` of `ℤ^(2k)`, multiplication by `ω` (with `ω² = a + b ω`)
has the integer matrix

    omegaT = [ 0   a · 1 ]
             [ 1   b · 1 ].

* `realify_unrealify`: an integer matrix `A` of size `k + k` that commutes with `omegaT` is
  `realify F` for the matrix `F = unrealify A` over the order whose entries are read from the first
  `k` columns of `A` (`F_ij = A_ij + ω · A_(k+i),j`). So the matrices that are linear over the order
  are exactly those that commute with multiplication by `ω`.
* `cm_hermitian_of_commuting_isometry`: over the order `ω² − ω + D = 0`, `D = D' + 1`, an integer
  matrix `A` that commutes with `omegaT` and satisfies `Aᵀ · traceForm G' · A = traceForm G` gives a
  Hermitian isometry: `Fᴴ G' F = G` for `F = unrealify A`.

With `Algebra/TraceForm.trace_form_isometry` this completes the dictionary between the two
descriptions of a lattice over the order of an imaginary quadratic field: Hermitian isometries of
lattices of rank `k` are the integer isometries of the trace forms of rank `2k` that commute with
`ω`.

Over a commutative ring: `blockRep_ofBlock`, the same criterion for block matrices.

The size `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.OrderLinear

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.TraceForm
open LeanProofs.IPRA.Algebra.TraceFormExact
open LeanProofs.IPRA.Algebra.IsometryNewtonStep (toZ_of_eqFm)

/-! ## Block matrices over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R] {a b : R} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication by `ω` on `R^ι ⊕ ω R^ι`. -/
def omegaBlock (a b : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 (a • (1 : Matrix ι ι R)) 1 (b • (1 : Matrix ι ι R))

/-- The matrix over the order read from the first block column. -/
def ofBlock (B : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Matrix ι ι (QuadraticAlgebra R a b) :=
  Matrix.of fun i j => ⟨B (Sum.inl i) (Sum.inl j), B (Sum.inr i) (Sum.inl j)⟩

theorem ofBlock_re (B : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    (ofBlock (a := a) (b := b) B).map QuadraticAlgebra.re = B.toBlocks₁₁ := rfl

theorem ofBlock_im (B : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    (ofBlock (a := a) (b := b) B).map QuadraticAlgebra.im = B.toBlocks₂₁ := rfl

/-- A block matrix that commutes with multiplication by `ω` is the block matrix of a matrix over
the order. -/
theorem blockRep_ofBlock (B : Matrix (ι ⊕ ι) (ι ⊕ ι) R)
    (h : B * omegaBlock a b = omegaBlock a b * B) :
    blockRep (ofBlock (a := a) (b := b) B) = B := by
  have hB := Matrix.fromBlocks_toBlocks B
  rw [← hB] at h
  simp only [omegaBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_inj] at h
  obtain ⟨h₁, -, h₂, -⟩ := h
  rw [blockRep, ofBlock_re, ofBlock_im]
  refine Eq.trans ?_ hB
  congr 1
  · simpa using h₁.symm
  · simpa using h₂.symm

end Ring

/-! ## Integer-term matrices -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- The integer matrix of multiplication by `ω`. -/
def omegaT : Mat (k + k) n := fun i j =>
  Fin.addCases
    (fun i₁ => Fin.addCases (fun _ => ZT.natLit 0)
      (fun j₂ => if i₁ = j₂ then a else ZT.natLit 0) j)
    (fun i₂ => Fin.addCases (fun j₁ => if i₂ = j₁ then ZT.natLit 1 else ZT.natLit 0)
      (fun j₂ => if i₂ = j₂ then b else ZT.natLit 0) j) i

/-- The matrix over the order with entries `A_ij + ω · A_(k+i),j`, `i, j < k`. -/
def unrealify (A : Mat (k + k) n) : QMat k n := fun i j =>
  ⟨A (Fin.castAdd k i) (Fin.castAdd k j), A (Fin.natAdd k i) (Fin.castAdd k j)⟩

theorem toZ_omegaT :
    Mat.toZ Γ (omegaT (k := k) a b) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (omegaBlock (ι := Fin k) (ZT.toZ Γ a) (ZT.toZ Γ b)) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [omegaT, Mat.toZ_apply, Fin.addCases_left, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, omegaBlock,
        Matrix.fromBlocks_apply₁₁]
      simp
    | right j =>
      simp only [omegaT, Mat.toZ_apply, Fin.addCases_left, Fin.addCases_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        omegaBlock, Matrix.fromBlocks_apply₁₂]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [omegaT, Mat.toZ_apply, Fin.addCases_left, Fin.addCases_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        omegaBlock, Matrix.fromBlocks_apply₂₁]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    | right j =>
      simp only [omegaT, Mat.toZ_apply, Fin.addCases_right, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, omegaBlock,
        Matrix.fromBlocks_apply₂₂]
      by_cases h : i = j
      · subst h; simp
      · simp [h]

theorem toQ_unrealify (A : Mat (k + k) n) :
    QMat.toQ Γ a b (unrealify A) =
      ofBlock ((Mat.toZ Γ A).submatrix finSumFinEquiv finSumFinEquiv) := by
  ext i j <;> simp [unrealify, ofBlock]

/-- **An integer matrix that commutes with multiplication by `ω` is linear over the order**:
it is `realify` of the matrix read from its first `k` columns. -/
theorem realify_unrealify (A : Mat (k + k) n)
    (h : Γ ⊢[PRAAx] Mat.eqFm (Mat.mul A (omegaT a b)) (Mat.mul (omegaT a b) A)) :
    Γ ⊢[PRAAx] Mat.eqFm (realify a b (unrealify A)) A := by
  refine Mat.derive ?_
  have h' := toZ_of_eqFm h
  simp only [Mat.toZ_mul, toZ_omegaT, Matrix.reindex_apply] at h'
  have e₁ : (omegaBlock (ι := Fin k) (ZT.toZ Γ a) (ZT.toZ Γ b)) =
      ((omegaBlock (ι := Fin k) (ZT.toZ Γ a) (ZT.toZ Γ b)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm).submatrix finSumFinEquiv finSumFinEquiv := by
    simp [Matrix.submatrix_submatrix]
  have hB : (Mat.toZ Γ A).submatrix finSumFinEquiv finSumFinEquiv *
        omegaBlock (ZT.toZ Γ a) (ZT.toZ Γ b) =
      omegaBlock (ZT.toZ Γ a) (ZT.toZ Γ b) *
        (Mat.toZ Γ A).submatrix finSumFinEquiv finSumFinEquiv := by
    rw [e₁, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h']
  rw [toZ_realify, toQ_unrealify, blockRep_ofBlock _ hB]
  simp [Matrix.reindex_apply, Matrix.submatrix_submatrix]

/-- **Over the order of an imaginary quadratic field**, `ω² − ω + D = 0` with `D = D' + 1`: an
integer matrix that commutes with multiplication by `ω` and carries the trace form of `G'` to that of
`G` is a Hermitian isometry from `G` to `G'`. -/
theorem cm_hermitian_of_commuting_isometry (D' : PTm n) (G G' : QMat k n) (A : Mat (k + k) n)
    (hω : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul A (omegaT (-ZT.ofNat (succ D')) (ZT.natLit 1)))
      (Mat.mul (omegaT (-ZT.ofNat (succ D')) (ZT.natLit 1)) A))
    (h : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose A) (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G')) A)
      (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G)) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1)
        (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1)
          (QMat.conjTranspose (ZT.natLit 1) (unrealify A)) G') (unrealify A)) G := by
  have hr := toZ_of_eqFm (realify_unrealify (-ZT.ofNat (succ D')) (ZT.natLit 1) A hω)
  have h' := toZ_of_eqFm h
  refine cm_isometry_of_trace_form D' G G' (unrealify A) (Mat.derive ?_)
  simp only [Mat.toZ_mul, Mat.toZ_transpose] at h' ⊢
  rw [hr]
  exact h'

#print axioms blockRep_ofBlock
#print axioms realify_unrealify
#print axioms cm_hermitian_of_commuting_isometry

end LeanProofs.IPRA.Algebra.OrderLinear
