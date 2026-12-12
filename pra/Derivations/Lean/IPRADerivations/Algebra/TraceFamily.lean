import IPRADerivations.Algebra.OrderLinear

/-!
# The family of trace forms classifies Hermitian isometries

A Hermitian form `h` over the order `ℤ[ω]`, `ω² = a + b ω`, has two integer trace forms on the
underlying lattice of twice the rank: `Tr(h(x, y))` and `Tr(ω · h(x, y))`. In the notation of
`Algebra/TraceForm` and `Algebra/OrderLinear` their matrices are `traceForm G` and
`traceForm (ω · G) = traceForm G · omegaT` (`traceForm_omega`).

* `trace_family_of_isometry`: a Hermitian isometry preserves both trace forms (it carries `c · G'` to
  `c · G` for every element `c` of the order, `isometry_smul`).
* `commute_of_two_forms`: for square matrices over a commutative ring, if `M A = T` and
  `M Ω A = T Ω` then `det M · (A Ω) = det M · (Ω A)`. (Multiply both by `adj M`.)
* `commute_of_trace_family`: hence an integer matrix `A` that carries `traceForm G'` to `traceForm G`
  and `traceForm (ω · G')` to `traceForm (ω · G)` satisfies `δ · (A · omegaT) = δ · (omegaT · A)` with
  `δ = det (Aᵀ · traceForm G')`.
* `cm_hermitian_of_trace_family`: over the order `ω² − ω + D = 0`, `D = D' + 1`, if moreover `δ = ±c`
  with `c` positive, then `Fᴴ G' F = G` for `F = unrealify A`.

So an integer isometry of the pair of trace forms of nondegenerate Hermitian lattices over the order
of an imaginary quadratic field is a Hermitian isometry: it commutes with `ω` (the factor `δ` is
cancelled in the calculus), so it is linear over the order, and then
`Algebra/OrderLinear.cm_hermitian_of_commuting_isometry` applies. This is the classifying property of
the stored trace forms `Tr(α · h)`, `α ∈ {1, ω}`.

The hypothesis `δ = ±c` says that `A` is nonsingular and the trace form of `G'` nondegenerate. The size
`k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.TraceFamily

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.TraceForm
open LeanProofs.IPRA.Algebra.TraceFormExact
open LeanProofs.IPRA.Algebra.OrderLinear
open LeanProofs.IPRA.Algebra.IsometryNewtonStep (toZ_of_eqFm conjFin_elim)

/-! ## Over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R]

/-- If `M A = T` and `M Ω A = T Ω`, then `A` commutes with `Ω` up to the factor `det M`. -/
theorem commute_of_two_forms {m : Type*} [Fintype m] [DecidableEq m] (M A T Ω : Matrix m m R)
    (h₁ : M * A = T) (h₂ : M * Ω * A = T * Ω) :
    M.det • (A * Ω) = M.det • (Ω * A) := by
  have e₁ : M.det • (A * Ω) = M.adjugate * (T * Ω) := by
    rw [← h₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul]
  have e₂ : M.det • (Ω * A) = M.adjugate * (T * Ω) := by
    rw [← h₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul]
  rw [e₁, e₂]

variable {a b : R} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplying a matrix over the order by `ω` multiplies its block matrix by that of `ω`. -/
theorem blockRep_omega_smul (X : Matrix ι ι (QuadraticAlgebra R a b)) :
    blockRep ((⟨0, 1⟩ : QuadraticAlgebra R a b) • X) = blockRep X * omegaBlock a b := by
  simp only [blockRep, omegaBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_smul]
  congr 1 <;> ext i j <;> simp <;> ring

end Ring

/-! ## Integer-term matrices -/

variable {k n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- The element `ω` of the order. -/
def omega : QT n := ⟨ZT.natLit 0, ZT.natLit 1⟩

/-- The trace form of `ω · G` is the trace form of `G` followed by multiplication by `ω`:
`Tr(ω · h(x, y)) = Tr(h(x, ω y))`. -/
theorem traceForm_omega (G : QMat k n) :
    Γ ⊢[PRAAx] Mat.eqFm (traceForm a b (QMat.smul a b omega G))
      (Mat.mul (traceForm a b G) (omegaT a b)) := by
  refine Mat.derive ?_
  have hω : QT.toQ Γ a b omega = (⟨0, 1⟩ : QT.Ring Γ a b) := by
    ext <;> simp [omega]
  simp only [traceForm, Mat.toZ_mul, toZ_realify, toZ_traceGramT, toZ_omegaT, QMat.toQ_smul, hω,
    blockRep_omega_smul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_assoc]

/-- A Hermitian isometry from `G` to `G'` is also one from `c · G` to `c · G'`, for every element `c`
of the order. -/
theorem isometry_smul (c : QT n) (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) (QMat.smul a b c G')) F)
      (QMat.smul a b c G) := by
  refine QMat.derive a b ?_
  have h' := QMat.toQ_of_eqFm a b h
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul] at h'
  simp only [QMat.toQ_conjTranspose, QMat.toQ_mul, QMat.toQ_smul, Matrix.mul_smul, Matrix.smul_mul,
    h']

/-- **A Hermitian isometry preserves both trace forms** `Tr(h)` and `Tr(ω · h)`. -/
theorem trace_family_of_isometry (G G' F : QMat k n)
    (h : Γ ⊢[PRAAx] QMat.eqFm (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b F) G') F) G) :
    (Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (realify a b F)) (traceForm a b G')) (realify a b F))
      (traceForm a b G)) ∧
    (Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose (realify a b F)) (traceForm a b (QMat.smul a b omega G')))
        (realify a b F))
      (traceForm a b (QMat.smul a b omega G))) :=
  ⟨trace_form_isometry a b G G' F h,
    trace_form_isometry a b _ _ F (isometry_smul a b omega G G' F h)⟩

/-- Cancel an integer factor of an integer matrix. -/
theorem cancel_int_matrix {m : ℕ} {e : ZT n} {X Y : Mat m n}
    (hcan : ∀ x y : ZT n, (Γ ⊢[PRAAx] ZT.eq (e * x) (e * y)) → (Γ ⊢[PRAAx] ZT.eq x y))
    (h : Γ ⊢[PRAAx] Mat.eqFm (Mat.smul e X) (Mat.smul e Y)) : Γ ⊢[PRAAx] Mat.eqFm X Y :=
  conjFin_intro fun i => conjFin_intro fun j => hcan _ _ (conjFin_elim (conjFin_elim h i) j)

/-- **Two trace forms force commutation with `ω`**, up to the determinant
`δ = det (Aᵀ · traceForm G')`. -/
theorem commute_of_trace_family (G G' : QMat k n) (A : Mat (k + k) n)
    (h₁ : Γ ⊢[PRAAx] Mat.eqFm (Mat.mul (Mat.mul (Mat.transpose A) (traceForm a b G')) A)
      (traceForm a b G))
    (h₂ : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose A) (traceForm a b (QMat.smul a b omega G'))) A)
      (traceForm a b (QMat.smul a b omega G))) :
    Γ ⊢[PRAAx] Mat.eqFm
      (Mat.smul (Mat.det (Mat.mul (Mat.transpose A) (traceForm a b G'))) (Mat.mul A (omegaT a b)))
      (Mat.smul (Mat.det (Mat.mul (Mat.transpose A) (traceForm a b G'))) (Mat.mul (omegaT a b) A)) := by
  refine Mat.derive ?_
  have e₁ := toZ_of_eqFm h₁
  have e₂ := toZ_of_eqFm h₂
  have eΩ' := toZ_of_eqFm (traceForm_omega (Γ := Γ) a b G')
  have eΩ := toZ_of_eqFm (traceForm_omega (Γ := Γ) a b G)
  simp only [Mat.toZ_mul, Mat.toZ_transpose] at e₁ e₂ eΩ' eΩ
  rw [eΩ', eΩ] at e₂
  have key := commute_of_two_forms ((Mat.toZ Γ A)ᵀ * Mat.toZ Γ (traceForm a b G')) (Mat.toZ Γ A)
    (Mat.toZ Γ (traceForm a b G)) (Mat.toZ Γ (omegaT a b)) e₁
    (by rw [← e₂]; simp only [Matrix.mul_assoc])
  simpa using key

/-- **The classifying property of the pair of trace forms**, over the order `ω² − ω + D = 0` with
`D = D' + 1`: an integer matrix that carries `Tr(h')` to `Tr(h)` and `Tr(ω · h')` to `Tr(ω · h)`, with
`det (Aᵀ · traceForm G') = ±c` for a positive `c`, is a Hermitian isometry. -/
theorem cm_hermitian_of_trace_family (D' : PTm n) (G G' : QMat k n) (A : Mat (k + k) n)
    {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ d)
    (hdet :
      (Γ ⊢[PRAAx] ZT.eq
        (Mat.det (Mat.mul (Mat.transpose A) (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G')))
        (ZT.ofNat c)) ∨
      (Γ ⊢[PRAAx] ZT.eq
        (Mat.det (Mat.mul (Mat.transpose A) (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G')))
        (-ZT.ofNat c)))
    (h₁ : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose A) (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G')) A)
      (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1) G))
    (h₂ : Γ ⊢[PRAAx] Mat.eqFm
      (Mat.mul (Mat.mul (Mat.transpose A)
        (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1)
          (QMat.smul (-ZT.ofNat (succ D')) (ZT.natLit 1) omega G'))) A)
      (traceForm (-ZT.ofNat (succ D')) (ZT.natLit 1)
        (QMat.smul (-ZT.ofNat (succ D')) (ZT.natLit 1) omega G))) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1)
        (QMat.mul (-ZT.ofNat (succ D')) (ZT.natLit 1)
          (QMat.conjTranspose (ZT.natLit 1) (unrealify A)) G') (unrealify A)) G :=
  cm_hermitian_of_commuting_isometry D' G G' A
    (cancel_int_matrix (fun _ _ hxy => cancel_int hc hdet hxy)
      (commute_of_trace_family _ _ G G' A h₁ h₂)) h₁

#print axioms trace_family_of_isometry
#print axioms commute_of_two_forms
#print axioms traceForm_omega
#print axioms cm_hermitian_of_trace_family

end LeanProofs.IPRA.Algebra.TraceFamily
