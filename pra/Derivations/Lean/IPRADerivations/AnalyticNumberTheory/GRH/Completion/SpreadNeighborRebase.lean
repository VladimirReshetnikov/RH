import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMatrix

/-!
# Reverse kernel and image in a new split basis

When A records pL' → L on the first side and its transpose
records pL → L' on the dual side, the former kernel and the
latter image are the two reverse modules modulo p². The only
matrix hypothesis here is that every column of A belongs to
the original cyclic span. The same pivot row r gives both the
kernel of A as r⊥ and the image of Aᵀ as Rr. In particular one
can compute the reverse label from this row without testing
whether its entries are units.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRebase

open_ipra
open SpreadNeighborMatrix (columns transpose pivotRow subst_columns subst_pivotRow)
open SpreadNeighborGenerator (position inside)
open SpreadNeighborReverse (multiplier subst_multiplier)
open SpreadNeighborKernel (annihilates subst_annihilates dot subst_dot)
open SpreadNeighborTest (test data)
open SpreadNeighborPlaces (multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def killed (A u : PTm 2) (p i z y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    annihilates (transpose A) u (Syn.shift p) (Syn.shift i)
      (pairT (var 0) (Syn.shift z)) (Syn.shift y))

def input (i z y : PTm n) := pairT i (pairT z y)

def image (A w : PTm 2) : PTm 2 :=
  dot A w (fstT (var 1)) (pairT (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

def applied (A w : PTm 2) (p i z y k : PTm n) :=
  rem (inst2 (image A w) k (input i z y)) (p*p)

ipra_subst killed [Syn.subst_shift,Syn.shift_subst,subst_annihilates]
ipra_subst input
ipra_subst applied [subst_input]

theorem image_at (A w : PTm 2) (i z y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (image A w) k (input i z y) ≐ dot A w i (pairT k z) y := by
  ipra_eval [image,input,subst_dot]

theorem kills (A v b u : PTm 2) (p i x z y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] columns A v b p i x z)
    (a : Γ ⊢[PRAAx] annihilates (transpose A) u p i (pivotRow v p i x z) y) :
    Γ ⊢[PRAAx] killed A u p i z y := by
  ipra_enter [ht] with [hp,h,a] using [Fermat.subst_prime,subst_columns,subst_annihilates,
    subst_pivotRow]
  exact SpreadNeighborSplit.vanishes _ _ _ _ _ _ _ _ _ hp.andE₁
    (SpreadNeighborMatrix.rows A v b _ _ _ _ _ hp h ht) a

theorem kernel (A v b u : PTm 2) (p i x z y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] columns A v b p i x z) :
    let k := killed A u p i z y
    let r := annihilates (transpose A) u p i (pivotRow v p i x z) y
    Γ ⊢[PRAAx] (k ⟶ r) ⋏ (r ⟶ k) := by
  intro k r
  refine .andI (.impI ?_) ?_
  · have e : k :: Γ ⊢[PRAAx] killed A u p i z y := Prf.hyp0
    have ht := inside (Γ := k :: Γ) v p i x
    unfold r pivotRow
    ipra_elim e at (position v p i x) with [ht] using [killed,subst_annihilates]
  · exact .impI (kills A v b u _ _ _ _ _ hp.wk h.wk Prf.hyp0)

theorem image_cyclic (A v b w : PTm 2) (p i x z y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] columns A v b p i x z) :
    Γ ⊢[PRAAx] multiple (transpose A) (image A w) p i (pivotRow v p i x z)
      (input i z y) (multiplier v w p i x y) := by
  ipra_enter [hk] with [hp,h] using [Fermat.subst_prime,subst_columns,subst_pivotRow,
    subst_input,subst_multiplier]
  ipra_rw [image_at]
  exact (SpreadNeighborSplit.scalar _ _ _ _ _ _ _ _ _ hp.andE₁
    (SpreadNeighborMatrix.cols A v b _ _ _ _ _ hp h hk)).eqTrans
      (congrAp2 remF (mul_comm _ _) (.eqRefl _))

theorem axis_image (A : PTm 2) (i z j a k : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ i)) :
    Γ ⊢[PRAAx] inst2 (image A test) k (input i z (data a j zero j)) ≐
      a*inst2 (transpose A) k (pairT j z) := by
  ipra_rw [image_at,SpreadNeighborTest.dot_at A _ _ _ _ _ _ hj hj,SpreadNeighborMatrix.transpose_at]
  ipra_ring

theorem cyclic_image (A v u : PTm 2) (p i x z y a : PTm n)
    (h : Γ ⊢[PRAAx] multiple (transpose A) u p i (pivotRow v p i x z) y a) :
    let j := position v p i x
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
      rem (inst2 u (var 0) (Syn.shift y)) (Syn.shift p*Syn.shift p) ≐
        applied A test (Syn.shift p) (Syn.shift i) (Syn.shift z)
          (data (Syn.shift a) (Syn.shift j) zero (Syn.shift j)) (var 0)) := by
  intro j
  have hj := inside (Γ := Γ) v p i x
  unfold j
  ipra_enter [hk] with [hj] using [SpreadNeighborGenerator.subst_position,subst_applied,
    SpreadNeighborTest.subst_data]
  unfold applied
  ipra_rw [axis_image _ _ _ _ _ _ hj]
  have e := h.allOpen.wk.impE hk
  simpa only [Syn.shift,subst_pivotRow,pivotRow,subst_pairT,SpreadNeighborGenerator.subst_position] using e

#print axioms kernel
#print axioms image_cyclic
#print axioms cyclic_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRebase
