import IPRADerivations.Algebra.IsometryBounds

/-!
# Vectors of bounded norm in a Gram form are bounded

For a Gram matrix `G = Bᴴ B` over the order `ω² − ω + D = 0`, `D = D' + 1`, and a vector `x`, with
`y = B x`, `Algebra/GramBounds` bounds the coordinates of `y` by `S = xᴴ G x`. Here the vector `x`
itself is bounded:

    N(det B) · N(x_i) ≤ 2^k · ∑_j N(adj(B)_ij) · N(y_j)        (`shell_bound`),

and each `N(y_j) ≤ S`. So when `det B ≠ 0` the vectors `x` with `xᴴ G x ≤ S` lie in an explicit box:
the shells of a definite lattice are finite, with an explicit search range.

Ingredients:

* `parallelogram`: `N(u + v) + N(u − v) = 2 N(u) + 2 N(v)`, for every order;
* `norm_add_le`: `N(u + v) ≤ 2 N(u) + 2 N(v)`, since `N(u − v) ≥ 0`;
* `norm_sumFin_le`: `N(∑_{j<k} u_j) ≤ 2^k · ∑_j N(u_j)`, by recursion (`p2 k` is the term `2^k`);
* `norm_congr`: the norm respects equality in the order;
* `adj_mulVec`: `det B · x = adj B · (B x)`, coordinate by coordinate;
* `zle_add_mono`, `zle_nat_mul`, `zle_nonneg_mul`, `zle_of_eq`, `sumFin_congr`: the integer order and
  sums.

The constant `2^k` is not sharp (Cauchy–Schwarz would give `k`). The rank `k` is a numeral of the
metatheory.
-/

namespace LeanProofs.IPRA.Algebra.ShellBounds

open_ipra
open Matrix
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.GramPositive
open LeanProofs.IPRA.Algebra.GramBounds
open LeanProofs.IPRA.Algebra.IsometryBounds (zle_of_eq_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The integer order and sums -/

theorem zle_add_mono {u v u' v' : ZT n} (h₁ : Γ ⊢[PRAAx] zle u v) (h₂ : Γ ⊢[PRAAx] zle u' v') :
    Γ ⊢[PRAAx] zle (u + u') (v + v') := by
  have e₁ := zle_toZ h₁
  have e₂ := zle_toZ h₂
  refine zle_of_toZ
    (monus (v.pos + u.neg) (u.pos + v.neg) + monus (v'.pos + u'.neg) (u'.pos + v'.neg)) ?_
  ipra_lc e₁ + e₂

theorem zle_nat_mul (c : PTm n) {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat c * u) (ZT.ofNat c * v) := by
  have e := zle_toZ h
  refine zle_of_toZ (c * monus (v.pos + u.neg) (u.pos + v.neg)) ?_
  ipra_lc Groth.ι (Q.mk Γ c) * e

theorem zle_nonneg_mul (c : PTm n) {u : ZT n} (h : Γ ⊢[PRAAx] zle (ZT.natLit 0) u) :
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (ZT.ofNat c * u) := by
  have e := zle_toZ h
  refine zle_of_toZ
    (c * monus (u.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + u.neg)) ?_
  ipra_lc Groth.ι (Q.mk Γ c) * e

theorem zle_of_eq {u v : ZT n} (e : Γ ⊢[PRAAx] ZT.eq u v) : Γ ⊢[PRAAx] zle u v := by
  refine zle_of_toZ zero ?_
  ipra_lc ZT.toZ_eq e

theorem sumFin_congr : {k : ℕ} → (f g : Fin k → ZT n) →
    (∀ j, Γ ⊢[PRAAx] ZT.eq (f j) (g j)) → (Γ ⊢[PRAAx] ZT.eq (ZT.sumFin f) (ZT.sumFin g))
  | 0, _, _, _ => ZT.derive rfl
  | _ + 1, f, g, h => by
    have h0 := h 0
    have hr := sumFin_congr (fun j => f j.succ) (fun j => g j.succ) fun j => h j.succ
    show Γ ⊢[PRAAx] ZT.eq (f 0 + ZT.sumFin fun j => f j.succ) (g 0 + ZT.sumFin fun j => g j.succ)
    ipra_lc ZT.toZ_eq h0 + ZT.toZ_eq hr

/-! ## The norm of a sum -/

/-- The parallelogram law for the norm form. -/
theorem parallelogram (a b : ZT n) (u v : QT n) :
    Γ ⊢[PRAAx] ZT.eq (norm a b (QT.add u v) + norm a b (QT.sub u v))
      (ZT.natLit 2 * norm a b u + ZT.natLit 2 * norm a b v) := by
  ipra_lc [norm, QT.add, QT.sub]

/-- `N(u + v) ≤ 2 N(u) + 2 N(v)`. -/
theorem norm_add_le (D' : PTm n) (u v : QT n) :
    Γ ⊢[PRAAx] zle (norm (cmA D') cmB (QT.add u v))
      (ZT.natLit 2 * norm (cmA D') cmB u + ZT.natLit 2 * norm (cmA D') cmB v) :=
  zle_of_eq_right (zle_add_right (norm_nonneg D' (QT.sub u v))) (parallelogram _ _ u v)

/-- The norm respects equality in the order. -/
theorem norm_congr (a b : ZT n) {z w : QT n} (h : Γ ⊢[PRAAx] QT.eqFm z w) :
    Γ ⊢[PRAAx] ZT.eq (norm a b z) (norm a b w) := by
  ipra_lc [norm] (ZT.toZ Γ z.re + ZT.toZ Γ w.re + ZT.toZ Γ b * ZT.toZ Γ z.im) * ZT.toZ_eq h.andE₁ +
    (ZT.toZ Γ b * ZT.toZ Γ w.re - ZT.toZ Γ a * (ZT.toZ Γ z.im + ZT.toZ Γ w.im)) * ZT.toZ_eq h.andE₂

/-- The term `2^k`. -/
def p2 : ℕ → PTm n
  | 0 => num 1
  | k + 1 => num 2 * p2 k

/-- The term `2^k − 1`. -/
def q2 : ℕ → PTm n
  | 0 => num 0
  | k + 1 => num 2 * q2 k + num 1

theorem p2_succ : (k : ℕ) → (Γ ⊢[PRAAx] (p2 k : PTm n) ≐ succ (q2 k))
  | 0 => by
    show Γ ⊢[PRAAx] (num 1 : PTm n) ≐ succ (num 0)
    ipra_ring
  | k + 1 => by
    show Γ ⊢[PRAAx] num 2 * p2 k ≐ succ (num 2 * q2 k + num 1)
    refine withEq (p2_succ k) fun f => ?_
    ipra_lc 2 * f

/-- `N(∑_{j<k} u_j) ≤ 2^k · ∑_j N(u_j)`. -/
theorem norm_sumFin_le (D' : PTm n) : {k : ℕ} → (u : Fin k → QT n) →
    (Γ ⊢[PRAAx] zle (norm (cmA D') cmB (QT.sumFin u))
      (ZT.ofNat (p2 k) * ZT.sumFin fun j => norm (cmA D') cmB (u j)))
  | 0, _ => by
    refine zle_of_eq ?_
    show Γ ⊢[PRAAx] ZT.eq (norm (cmA D') cmB QT.zero) (ZT.ofNat (num 1) * ZT.natLit 0)
    ipra_lc [norm, QT.zero, cmA, cmB]
  | k + 1, u => by
    have ih := norm_sumFin_le D' fun j => u j.succ
    have h1 := norm_add_le (Γ := Γ) D' (u 0) (QT.sumFin fun j => u j.succ)
    have hN0 := norm_nonneg (Γ := Γ) D' (u 0)
    have a1 : Γ ⊢[PRAAx] zle (ZT.natLit 2 * norm (cmA D') cmB (u 0))
        (ZT.ofNat (num 2 * p2 k) * norm (cmA D') cmB (u 0)) := by
      refine zle_of_eq_right (zle_add_right (zle_nonneg_mul (num 2 * q2 k) hN0)) ?_
      refine withEq (p2_succ (Γ := Γ) k) fun f => ?_
      ipra_lc -(2 * ZT.toZ Γ (norm (cmA D') cmB (u 0))) * f
    have a2 : Γ ⊢[PRAAx] zle (ZT.natLit 2 * norm (cmA D') cmB (QT.sumFin fun j => u j.succ))
        (ZT.ofNat (num 2 * p2 k) * ZT.sumFin fun j => norm (cmA D') cmB (u j.succ)) := by
      refine zle_of_eq_right (zle_nat_mul (num 2) ih) ?_
      ipra_lc
    refine zle_trans' h1 (zle_of_eq_right (zle_add_mono a1 a2) ?_)
    show Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (num 2 * p2 k) * norm (cmA D') cmB (u 0) +
        ZT.ofNat (num 2 * p2 k) * ZT.sumFin fun j => norm (cmA D') cmB (u j.succ))
      (ZT.ofNat (num 2 * p2 k) *
        (norm (cmA D') cmB (u 0) + ZT.sumFin fun j => norm (cmA D') cmB (u j.succ)))
    ipra_lc

/-! ## The vector itself -/

variable {k : ℕ}

/-- `det B · x = adj B · (B x)`. -/
theorem adj_mulVec (a b : ZT n) (B : QMat k n) (x : QVec k n) (i : Fin k) :
    Γ ⊢[PRAAx] QT.eqFm (QT.mul a b (QMat.det a b B) (x i))
      (mulVec a b (QMat.adj a b B) (mulVec a b B x) i) := by
  refine QT.derive a b ?_
  have e : toQv Γ a b (mulVec a b (QMat.adj a b B) (mulVec a b B x)) =
      (QMat.toQ Γ a b B).det • toQv Γ a b x := by
    rw [toQ_mulVec, toQ_mulVec, QMat.toQ_adj, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have ei := congrFun e i
  simp only [QT.toQ_mul, QMat.toQ_det]
  exact ei.symm

/-- **The coordinates of `x` are bounded by those of `B x`**:
`N(det B) · N(x_i) ≤ 2^k · ∑_j N(adj(B)_ij) · N((B x)_j)`. -/
theorem shell_bound (D' : PTm n) (B : QMat k n) (x : QVec k n) (i : Fin k) :
    Γ ⊢[PRAAx] zle
      (norm (cmA D') cmB (QMat.det (cmA D') cmB B) * norm (cmA D') cmB (x i))
      (ZT.ofNat (p2 k) * ZT.sumFin fun j =>
        norm (cmA D') cmB (QMat.adj (cmA D') cmB B i j) *
          norm (cmA D') cmB (mulVec (cmA D') cmB B x j)) := by
  have e1 := norm_mul (Γ := Γ) (cmA D') cmB (QMat.det (cmA D') cmB B) (x i)
  have e2 := norm_congr (cmA D') cmB (adj_mulVec (Γ := Γ) (cmA D') cmB B x i)
  have e12 : Γ ⊢[PRAAx] ZT.eq
      (norm (cmA D') cmB (QMat.det (cmA D') cmB B) * norm (cmA D') cmB (x i))
      (norm (cmA D') cmB
        (mulVec (cmA D') cmB (QMat.adj (cmA D') cmB B) (mulVec (cmA D') cmB B x) i)) := by
    ipra_lc -ZT.toZ_eq e1 + ZT.toZ_eq e2
  have b1 := norm_sumFin_le (Γ := Γ) D' fun j =>
    QT.mul (cmA D') cmB (QMat.adj (cmA D') cmB B i j) (mulVec (cmA D') cmB B x j)
  have e3 := sumFin_congr (Γ := Γ)
    (fun j => norm (cmA D') cmB
      (QT.mul (cmA D') cmB (QMat.adj (cmA D') cmB B i j) (mulVec (cmA D') cmB B x j)))
    (fun j => norm (cmA D') cmB (QMat.adj (cmA D') cmB B i j) *
      norm (cmA D') cmB (mulVec (cmA D') cmB B x j))
    fun j => norm_mul (cmA D') cmB _ _
  have e3' : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (p2 k) * ZT.sumFin fun j => norm (cmA D') cmB
        (QT.mul (cmA D') cmB (QMat.adj (cmA D') cmB B i j) (mulVec (cmA D') cmB B x j)))
      (ZT.ofNat (p2 k) * ZT.sumFin fun j =>
        norm (cmA D') cmB (QMat.adj (cmA D') cmB B i j) *
          norm (cmA D') cmB (mulVec (cmA D') cmB B x j)) := by
    ipra_lc Groth.ι (Q.mk Γ (p2 k)) * ZT.toZ_eq e3
  exact zle_trans' (zle_of_eq e12) (zle_of_eq_right b1 e3')

#print axioms norm_sumFin_le
#print axioms shell_bound

end LeanProofs.IPRA.Algebra.ShellBounds
