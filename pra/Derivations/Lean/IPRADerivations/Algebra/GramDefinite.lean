import IPRADerivations.Algebra.GramPositive
import IPRADerivations.Algebra.NormDefinite

/-!
# Gram forms over the order of an imaginary quadratic field are definite on the image

For a Gram matrix `G = Bᴴ B` over the order `ω² − ω + D = 0`, `D = D' + 1`, and a vector `x`,
`Algebra/GramPositive.gram_hnorm` gives `xᴴ G x = ∑_i N((B x)_i) ≥ 0`.

* `eq_zero_of_add_eq_zero`: if `u, v ≥ 0` are integer terms and `u + v = 0`, then `u = 0` and `v = 0`;
* `sumFin_eq_zero`: a sum of nonnegative integer terms that is `0` has all its terms `0`;
* `gram_definite`: if `∑_i N((B x)_i) = 0` then `B x = 0`, coordinate by coordinate;
* `hnorm_gram_eq_zero`: if `xᴴ (Bᴴ B) x = 0` then `B x = 0`.

So the form with Gram matrix `Bᴴ B` vanishes at `x` only when `B x = 0`. When `B` is the matrix of a
basis of a lattice (so that `B x = 0` forces `x = 0`) the form is positive definite: this is
"definite" for the unitary lattices of the proof plan, in every rank, from the rank-one statements of
`Algebra/NormPositive` and `Algebra/NormDefinite`.

The rank `k` is a numeral of the metatheory.
-/

namespace LeanProofs.IPRA.Algebra.GramDefinite

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.NormPositive
open LeanProofs.IPRA.Algebra.NormDefinite
open LeanProofs.IPRA.Algebra.GramPositive

variable {k n : ℕ} {Γ : List (Fm PTm n)}

/-- Two nonnegative integer terms with sum zero are both zero. -/
theorem eq_zero_of_add_eq_zero {u v : ZT n} (hu : Γ ⊢[PRAAx] zle (ZT.natLit 0) u)
    (hv : Γ ⊢[PRAAx] zle (ZT.natLit 0) v) (h : Γ ⊢[PRAAx] ZT.eq (u + v) (ZT.natLit 0)) :
    (Γ ⊢[PRAAx] ZT.eq u (ZT.natLit 0)) ∧ (Γ ⊢[PRAAx] ZT.eq v (ZT.natLit 0)) := by
  have eu := zle_toZ hu
  have ev := zle_toZ hv
  have nat : Γ ⊢[PRAAx]
      monus (u.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + u.neg) +
        monus (v.pos + (ZT.natLit 0 : ZT n).neg) ((ZT.natLit 0 : ZT n).pos + v.neg) ≐ zero := by
    ipra_lc eu + ev + ZT.toZ_eq h
  have hWu := Common.add_eq_zero_left nat
  have hWv := Common.add_eq_zero_right nat
  refine ⟨?_, ?_⟩
  · ipra_lc -eu + natEq hWu
  · ipra_lc -ev + natEq hWv

/-- A sum of nonnegative integer terms that vanishes has all its terms zero. -/
theorem sumFin_eq_zero : {k : ℕ} → (f : Fin k → ZT n) →
    (∀ i, Γ ⊢[PRAAx] zle (ZT.natLit 0) (f i)) →
    (Γ ⊢[PRAAx] ZT.eq (ZT.sumFin f) (ZT.natLit 0)) → ∀ i, Γ ⊢[PRAAx] ZT.eq (f i) (ZT.natLit 0)
  | 0, _, _, _, i => i.elim0
  | _ + 1, f, hpos, h, i => by
    have hs := zle_sumFin_nonneg (fun j => f j.succ) fun j => hpos j.succ
    have both := eq_zero_of_add_eq_zero (hpos 0) hs h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact both.1
    · exact sumFin_eq_zero (fun j => f j.succ) (fun j => hpos j.succ) both.2 j

/-- **Definiteness on the image**: if `∑_i N((B x)_i) = 0` then `B x = 0`. -/
theorem gram_definite (D' : PTm n) (B : QMat k n) (x : QVec k n)
    (h : Γ ⊢[PRAAx] ZT.eq
      (ZT.sumFin fun i => norm (cmA D') cmB (mulVec (cmA D') cmB B x i)) (ZT.natLit 0))
    (i : Fin k) : Γ ⊢[PRAAx] QT.eqFm (mulVec (cmA D') cmB B x i) QT.zero :=
  norm_eq_zero D' _ (sumFin_eq_zero _ (fun _ => norm_nonneg D' _) h i)

/-- **A Gram form vanishes at `x` only if `B x = 0`**: if `xᴴ (Bᴴ B) x = 0` then `B x = 0`. -/
theorem hnorm_gram_eq_zero (D' : PTm n) (B : QMat k n) (x : QVec k n)
    (h : Γ ⊢[PRAAx] QT.eqFm
      (hnorm (cmA D') cmB (QMat.mul (cmA D') cmB (QMat.conjTranspose cmB B) B) x) QT.zero)
    (i : Fin k) : Γ ⊢[PRAAx] QT.eqFm (mulVec (cmA D') cmB B x i) QT.zero := by
  refine gram_definite D' B x ?_ i
  have g := (gram_hnorm (Γ := Γ) (cmA D') cmB B x).andE₁
  ipra_lc [QT.ofInt, QT.zero] ZT.toZ_eq h.andE₁ - ZT.toZ_eq g

#print axioms sumFin_eq_zero
#print axioms hnorm_gram_eq_zero

end LeanProofs.IPRA.Algebra.GramDefinite
