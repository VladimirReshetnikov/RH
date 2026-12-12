import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGenerator

/-!
# Reverse module at a split place

Write the marked split row as v and j for the coordinate in
SpreadNeighborGenerator. Of the elements of Rv only zero is
orthogonal to e_j. On the other side every row w differs from
some a·e_j by a member of (Rv)⊥. Thus, for a lattice enlarged to
the inverse image of Rv × (Rv)⊥ and divided by p, the candidate
reverse vector is p·e_j on the second side.

The assertions here concern the original coordinates modulo p².
Realizing p·e_j in a new integral split basis requires a separate
change of coordinates. No change of basis or local freeness is
assumed in these finite row calculations.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReverse

open_ipra
open SpreadNeighborKernel (annihilates dot body_at)
open SpreadNeighborPlaces (multiple subst_multiple)
open SpreadNeighborGenerator (position factors payload inside generated factorization subst_position)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPivot (silent)
open SpreadNeighborTest (test data dot_at difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vector (j : PTm n) := data one j zero j

def multiplier (v w : PTm 2) (p i x y : PTm n) := dot (factors v) w i (payload p i x) y

def subtract (w : PTm 2) : PTm 2 :=
  inst2 w (var 0) (fstT (var 1)) +
    fstT (sndT (var 1))*eqb (sndT (sndT (var 1))) (var 0)

def residual (p j a y : PTm n) := pairT y (pairT (pred (p*p)*a) j)

ipra_subst vector [SpreadNeighborTest.subst_data]
ipra_subst multiplier [SpreadNeighborKernel.subst_dot,SpreadNeighborGenerator.subst_payload]
ipra_subst residual

theorem axis (w : PTm 2) (i j y : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ i)) :
    Γ ⊢[PRAAx] dot w test i y (vector j) ≐ inst2 w j y :=
  (dot_at _ _ _ _ _ _ _ hj hj).eqTrans (by ipra_ring)

theorem zero_entry (v w : PTm 2) (p i x y a t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] multiple v w p i x y a)
    (e : Γ ⊢[PRAAx] rem (inst2 w (position v p i x) y) (p*p) ≐ zero)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 w t y) (p*p) ≐ zero := by
  have at_t : Γ ⊢[PRAAx] rem (inst2 w t y) (p*p) ≐ rem (a*inst2 v t x) (p*p) := by
    ipra_elim h at t with [ht] using [multiple]
  let j := position v p i x
  have at_j : Γ ⊢[PRAAx] rem (inst2 w j y) (p*p) ≐ rem (a*inst2 v j x) (p*p) := by
    have hj := inside (Γ := Γ) v p i x
    ipra_elim h at j with [hj] using [multiple]
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  refine at_t.eqTrans ((rem_mul_congr pos (.eqRefl _) (generated v _ _ _ _ hp ht)).eqTrans ?_)
  ipra_rw [(mul_assoc a _ _).eqSymm]
  refine (rem_mul_congr pos (at_j.eqSymm.eqTrans (e.eqTrans (rem_zero _).eqSymm))
    (.eqRefl _)).eqTrans ?_
  ipra_rw [zero_mul,rem_zero]

theorem forced_zero (v w : PTm 2) (p i x y a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] multiple v w p i x y a)
    (e : Γ ⊢[PRAAx] rem (inst2 w (position v p i x) y) (p*p) ≐ zero) :
    Γ ⊢[PRAAx] silent w (p*p) i y := by
  ipra_enter [ht] with [hp,h,e] using [Fermat.subst_prime,subst_multiple,subst_position]
  exact zero_entry _ _ _ _ _ _ _ _ hp h e ht

theorem cyclic_kernel (v w : PTm 2) (p i x y a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] multiple v w p i x y a) :
    let killed := annihilates w test p i y (vector (position v p i x))
    let null := silent w (p*p) i y
    Γ ⊢[PRAAx] (killed ⟶ null) ⋏ (null ⟶ killed) := by
  dsimp only [annihilates]
  ipra_rw [axis w _ _ _ (inside v p i x)]
  exact .andI (.impI (forced_zero v w _ _ _ _ _ hp.wk h.wk Prf.hyp0))
    (.impI (SpreadNeighborDescent.at_index _ _ _ _ _ Prf.hyp0 (inside _ _ _ _)))

theorem subtract_at (w : PTm 2) (p j a y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (subtract w) t (residual p j a y) ≐
      inst2 w t y + (pred (p*p)*a)*eqb j t := by
  ipra_eval [subtract,residual]
  exact congrAdd (congrInst2 w (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

theorem subtract_dot (v w : PTm 2) (p i j a x y : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ i)) :
    Γ ⊢[PRAAx] dot v (subtract w) i x (residual p j a y) ≐
      dot v w i x y + pred (p*p)*(a*inst2 v j x) := by
  refine .eqTrans ?_ (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) (sum_delta v hj))))
  unfold dot
  ipra_sum_lin on (succ i) [ht] using [subst_residual]
  rw [inst2_dB]
  ipra_rw [body_at v (subtract w),body_at v w,subtract_at,fst_pair,snd_pair]
  ipra_ring

theorem coset (v w : PTm 2) (p i x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    let j := position v p i x
    let a := multiplier v w p i x y
    Γ ⊢[PRAAx] annihilates v (subtract w) p i x (residual p j a y) := by
  intro j a
  unfold annihilates
  ipra_rw [subtract_dot v w p i j a x y (inside _ _ _ _)]
  exact difference (two_square hp.andE₁)
    ((SpreadNeighborSplit.scalar _ _ _ _ _ _ _ _ _ hp.andE₁ (factorization v _ _ _ hp)).eqTrans
      (congrAp2 remF (mul_comm _ _) (.eqRefl _)))

#print axioms cyclic_kernel
#print axioms coset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborReverse
