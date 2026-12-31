import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerSigned

/-! # Simultaneous lifts of rectangular matrices

A local matrix at p takes the row index before the parameter
containing p. Exchange the two arguments before and after applying
the vector construction. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def swap (f : ZB) : ZB :=
  ZB.bundle (k := 2) (f.val (var 0) (pairT (var 2) (pairT (var 1) (var 3))))

theorem swap_at (f : ZB) (i p x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((swap f).val j (pairT i (pairT p x)))
      (f.val j (pairT p (pairT i x))) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 2)
    (f.val (var 0) (pairT (var 2) (pairT (var 1) (var 3)))) j ![i,p,x]
  simp only [ZB.subst_val,subst_pairT] at e
  exact e

def patchMatrix (R : ZB) := swap (patched (swap R))

theorem matrix_at (R : ZB) (K x p i j : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] remainder ((patchMatrix R).val j (pairT i (pairT K x))) (primePart p K) ≐
      remainder (R.val j (pairT i (pairT p x))) (primePart p K) := by
  have d := part_positive p K hp
  exact (remainder_congr d (swap_at _ i K x j)).eqTrans
    ((patched_at (swap R) K (pairT i x) p j hk hp hlt).eqTrans
      (remainder_congr d (swap_at R p i x j)))

theorem patched_matrix (R : ZB) (K x p L W : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] ZB.matrixMod (patchMatrix R) R L W (pairT K x) (pairT p x) (primePart p K) := by
  unfold ZB.matrixMod ZB.sameMod
  ipra_enter [_hi,_hj] with [hk,hp,hlt] using [subst_primePart,subst_pairT,Fermat.subst_prime]
  exact matrix_at R _ _ _ _ _ hk hp hlt

#print axioms swap_at
#print axioms matrix_at
#print axioms patched_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
