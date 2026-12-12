import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Algebra.TraceFormExact

/-!
# The neighbor of a Hermitian lattice at an element of the order

Let `G` be the Gram matrix of a Hermitian lattice of rank `m + 1` over the order `ℤ[ω]`,
`ω² = a + b ω`, in a basis `e_0, e_1, …, e_m`, and let `π` be an element of the order. Suppose the
first basis vector is orthogonal to the others modulo `π`:

    G_{0j} = π · β_j,   G_{i0} = π̄ · γ_i     (i, j ≥ 1)

(for Hermitian `G`, `γ_i` is the conjugate of `β_i`). The neighbor lattice is spanned by
`(π/π̄) e_0, e_1, …, e_m`. Its Gram matrix is

    G'_{00} = G_{00},  G'_{0j} = π̄ · β_j,  G'_{i0} = π · γ_i,  G'_{ij} = G_{ij}   (i, j ≥ 1),

again with entries in the order. With `S = diag(π, π̄, …, π̄)`, so that the change of basis is `S / π̄`:

* `split_neighbor`: `Sᴴ G S = N(π) · G'`, where `N(π) = π π̄`;
* `split_neighbor_det`: `N(π)^(m+1) · det G = N(π)^(m+1) · det G'`.
* `split_neighbor_det_exact`: if `N(π)` is a positive natural number, then `det G = det G'`.
  (`cancel_norm_pow` removes the power one factor at a time with `TraceFormExact.cancel_order`.)

So the neighbor has an integral Gram matrix and the same determinant: the neighbor of a self-dual
lattice is self-dual. For a prime `p = π π̄` that splits in
the order this is the step "the proposed neighbor is a self-dual lattice" of the neighbor route of
the proof plan, in a basis adapted to the neighbor and for a principal prime `π`. The statements are
identities and hold for every `π`; nothing is divided.

Over a commutative ring with an involution: `scale_gram`, `scale_det`, `neighbor_det`.

The rank `m + 1` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.SplitNeighbor

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn Matrix
open scoped Fm
open LeanProofs.IPRA.Algebra.HermitianForms (norm mul_conj)
open LeanProofs.IPRA.Algebra.TraceFormExact (cancel_int cancel_order)

/-! ## Over a commutative ring with an involution -/

section Ring

variable {S : Type*} [CommRing S] [StarRing S] {m : ℕ}

/-- `diag(π, π̄, …, π̄)`. -/
def scale (π : S) : Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.diagonal (Fin.cases π fun _ => star π : Fin (m + 1) → S)

/-- `Sᴴ G S = (π π̄) · G'` for the neighbor Gram matrix `G'`. -/
theorem scale_gram (π : S) (G G' : Matrix (Fin (m + 1)) (Fin (m + 1)) S) (β γ : Fin m → S)
    (h00 : G' 0 0 = G 0 0)
    (hrow : ∀ j, G 0 j.succ = π * β j) (hrow' : ∀ j, G' 0 j.succ = star π * β j)
    (hcol : ∀ i, G i.succ 0 = star π * γ i) (hcol' : ∀ i, G' i.succ 0 = π * γ i)
    (hrest : ∀ i j : Fin m, G' i.succ j.succ = G i.succ j.succ) :
    (scale π)ᴴ * G * scale π = (π * star π) • G' := by
  ext i j
  simp only [scale, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cases_zero, h00]
    ring
  · simp only [Fin.cases_zero, Fin.cases_succ, hrow, hrow']
    ring
  · simp only [Fin.cases_zero, Fin.cases_succ, star_star, hcol, hcol']
    ring
  · simp only [Fin.cases_succ, star_star, hrest]
    ring

theorem scale_det (π : S) : (scale (m := m) π).det = π * star π ^ m := by
  simp [scale, Matrix.det_diagonal, Fin.prod_univ_succ]

/-- The determinants of `G` and of its neighbor agree up to the power `(π π̄)^(m+1)`. -/
theorem neighbor_det (π : S) (G G' : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (h : (scale π)ᴴ * G * scale π = (π * star π) • G') :
    (π * star π) ^ (m + 1) * G.det = (π * star π) ^ (m + 1) * G'.det := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, scale_det, Matrix.det_smul,
    Fintype.card_fin] at e
  rw [← e]
  simp only [star_mul', star_pow, star_star]
  ring

end Ring

/-! ## Matrices over the order -/

variable {m n : ℕ} {Γ : List (Fm PTm n)} (a b : ZT n)

/-- `diag(π, π̄, …, π̄)`. -/
def scaleT (π : QT n) : QMat (m + 1) n := fun i j =>
  if i = j then (Fin.cases π (fun _ => QT.conj b π) i : QT n) else QT.zero

/-- The Gram matrix of the neighbor. -/
def neighborT (π : QT n) (G : QMat (m + 1) n) (β γ : Fin m → QT n) : QMat (m + 1) n := fun i j =>
  Fin.cases (Fin.cases (G 0 0) (fun j' => QT.mul a b (QT.conj b π) (β j')) j)
    (fun i' => Fin.cases (QT.mul a b π (γ i')) (fun j' => G i'.succ j'.succ) j) i

/-- `zᵏ` for a numeral `k`. -/
def powT (z : QT n) : ℕ → QT n
  | 0 => QT.one
  | k + 1 => QT.mul a b (powT z k) z

@[simp] theorem toQ_powT (z : QT n) : (k : ℕ) →
    QT.toQ Γ a b (powT a b z k) = QT.toQ Γ a b z ^ k
  | 0 => by simp [powT]
  | k + 1 => by rw [powT, QT.toQ_mul, toQ_powT z k, pow_succ]

theorem toQ_scaleT (π : QT n) :
    QMat.toQ Γ a b (scaleT (m := m) b π) = scale (QT.toQ Γ a b π) := by
  refine Matrix.ext fun i j => ?_
  simp only [QMat.toQ_apply, scaleT, scale, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · simp [h]

/-- **The Gram matrix of the neighbor**: `Sᴴ G S = N(π) · G'`. -/
theorem split_neighbor (π : QT n) (G : QMat (m + 1) n) (β γ : Fin m → QT n)
    (hrow : ∀ j, Γ ⊢[PRAAx] QT.eqFm (G 0 j.succ) (QT.mul a b π (β j)))
    (hcol : ∀ i, Γ ⊢[PRAAx] QT.eqFm (G i.succ 0) (QT.mul a b (QT.conj b π) (γ i))) :
    Γ ⊢[PRAAx] QMat.eqFm
      (QMat.mul a b (QMat.mul a b (QMat.conjTranspose b (scaleT b π)) G) (scaleT b π))
      (QMat.smul a b (QT.mul a b π (QT.conj b π)) (neighborT a b π G β γ)) := by
  refine QMat.derive a b ?_
  simp only [QMat.toQ_mul, QMat.toQ_conjTranspose, QMat.toQ_smul, QT.toQ_mul, QT.toQ_conj,
    toQ_scaleT]
  refine scale_gram (QT.toQ Γ a b π) _ _ (fun j => QT.toQ Γ a b (β j))
    (fun i => QT.toQ Γ a b (γ i)) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [neighborT]
  · intro j
    simpa using QT.toQ_eq a b (hrow j)
  · intro j
    simp [neighborT]
  · intro i
    simpa using QT.toQ_eq a b (hcol i)
  · intro i
    simp [neighborT]
  · intro i j
    simp [neighborT]

/-- **The determinant of the neighbor**: `N(π)^(m+1) · det G = N(π)^(m+1) · det G'`. -/
theorem split_neighbor_det (π : QT n) (G : QMat (m + 1) n) (β γ : Fin m → QT n)
    (hrow : ∀ j, Γ ⊢[PRAAx] QT.eqFm (G 0 j.succ) (QT.mul a b π (β j)))
    (hcol : ∀ i, Γ ⊢[PRAAx] QT.eqFm (G i.succ 0) (QT.mul a b (QT.conj b π) (γ i))) :
    Γ ⊢[PRAAx] QT.eqFm
      (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) (m + 1)) (QMat.det a b G))
      (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) (m + 1))
        (QMat.det a b (neighborT a b π G β γ))) := by
  refine QT.derive a b ?_
  have h := QMat.toQ_of_eqFm a b (split_neighbor a b π G β γ hrow hcol)
  simp only [QMat.toQ_mul, QMat.toQ_conjTranspose, QMat.toQ_smul, QT.toQ_mul, QT.toQ_conj,
    toQ_scaleT] at h
  simpa using neighbor_det (QT.toQ Γ a b π) _ _ h

/-- Cancel a power of the norm of `π`, when the norm is a positive natural number. -/
theorem cancel_norm_pow (π : QT n) {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ ConciseIPRA.PTm.succ d)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat c)) {z w : QT n} : (k : ℕ) →
    (Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) k) z)
      (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) k) w)) → (Γ ⊢[PRAAx] QT.eqFm z w)
  | 0, h => QT.derive a b (by simpa using QT.toQ_eq a b h)
  | k + 1, h => by
    have hπ := QT.toQ_eq a b (mul_conj (Γ := Γ) a b π)
    have h' := QT.toQ_eq a b h
    have h1 : Γ ⊢[PRAAx] QT.eqFm
        (QT.mul a b (QT.ofInt (norm a b π))
          (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) k) z))
        (QT.mul a b (QT.ofInt (norm a b π))
          (QT.mul a b (powT a b (QT.mul a b π (QT.conj b π)) k) w)) := by
      refine QT.derive a b ?_
      simp only [QT.toQ_mul, toQ_powT, QT.toQ_conj] at h' hπ ⊢
      rw [← hπ]
      linear_combination h'
    exact cancel_norm_pow π hc hN k
      (cancel_order a b (fun _ _ hxy => cancel_int hc (.inl hN) hxy) h1)

/-- **The neighbor has the same determinant**, when `N(π)` is a positive natural number (for
instance a prime `p = π π̄` that splits in the order). In particular the neighbor of a self-dual
lattice is self-dual. -/
theorem split_neighbor_det_exact (π : QT n) (G : QMat (m + 1) n) (β γ : Fin m → QT n)
    {c d : PTm n} (hc : Γ ⊢[PRAAx] c ≐ ConciseIPRA.PTm.succ d)
    (hN : Γ ⊢[PRAAx] ZT.eq (norm a b π) (ZT.ofNat c))
    (hrow : ∀ j, Γ ⊢[PRAAx] QT.eqFm (G 0 j.succ) (QT.mul a b π (β j)))
    (hcol : ∀ i, Γ ⊢[PRAAx] QT.eqFm (G i.succ 0) (QT.mul a b (QT.conj b π) (γ i))) :
    Γ ⊢[PRAAx] QT.eqFm (QMat.det a b G) (QMat.det a b (neighborT a b π G β γ)) :=
  cancel_norm_pow a b π hc hN (m + 1) (split_neighbor_det a b π G β γ hrow hcol)

#print axioms scale_gram
#print axioms split_neighbor
#print axioms split_neighbor_det
#print axioms split_neighbor_det_exact

end LeanProofs.IPRA.Algebra.SplitNeighbor
