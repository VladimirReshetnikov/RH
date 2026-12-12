import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborColumnClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratorRows

/-! The local generator tests are preserved by taking integral
combinations of all tested columns, including at a zero mark. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGeneratorClosure

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborIntegral (integral subst_integral column subst_column)
open SpreadNeighborIntegralBasis (Basis shape subst_shape coordinate local_form)
open SpreadNeighborResidueMatrix (linear subst_linear)
open SpreadNeighborKernel (annihilates subst_annihilates)
open SpreadNeighborAdjunction (orthogonal subst_orthogonal)
open SpreadNeighborOrthogonalLines (products subst_products)
open SpreadNeighborGeneratorRows (atPlaces subst_atPlaces onColumns subst_onColumns)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {H : SpreadNeighborBasisChange.Basis}
variable {X Y i f p z y l N j : PTm n}

def tested (u W : PTm 2) (p i l N z y X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    orthogonal u W (Syn.shift p) (Syn.shift i)
      (pairT (Syn.shift l) (column (Syn.shift X) (Syn.shift y) (var 0))) (Syn.shift z))

ipra_subst tested [Syn.subst_shift,Syn.shift_subst,subst_orthogonal,subst_column]

theorem side_at {u W : PTm 2} {k : PTm n} (h : Γ ⊢[PRAAx] tested u W p i l N z y X)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] annihilates W u p i (pairT k z) (pairT l (column X y j)) := by
  have r : Γ ⊢[PRAAx] orthogonal u W p i (pairT l (column X y j)) z := by
    ipra_elim h at j with [hj] using [subst_orthogonal,subst_column]
  ipra_elim r at k with [hk] using [subst_annihilates]

theorem both_at {u w : PTm 2}
    (h : Γ ⊢[PRAAx] onColumns H u w p i f N z y X)
    (hj : Γ ⊢[PRAAx] lt j N) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] products H u w p i (pairT l z) (pairT l (column X y j)) := by
  have r : Γ ⊢[PRAAx] atPlaces H u w p i f z (column X y j) := by
    ipra_elim h at j with [hj] using [subst_atPlaces,subst_column]
  ipra_elim r at l with [hl] using [subst_products]

theorem one_side (Q W : PTm 2) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hb : Γ ⊢[PRAAx] shape B N (p*p) y)
    (hx : Γ ⊢[PRAAx] integral X N) (hy : Γ ⊢[PRAAx] integral Y N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] tested (coordinate B Q) W p i l N z y X) :
    Γ ⊢[PRAAx] orthogonal (coordinate B Q) W p i
      (pairT l (column (rightMap X Y N N N) y j)) z := by
  ipra_enter [hk] with [hp,hb,hx,hy,hj,h] using [Fermat.subst_prime,subst_shape,
    subst_integral,subst_tested,subst_rightMap,subst_column,subst_annihilates]
  unfold annihilates
  ipra_rw [local_form _ _ _ _ _ _ _ _ _ _ _ hb]
  apply SpreadNeighborColumnClosure.vanish _ _ (le_trans Common.one_le_two (two_square hp.andE₁)) hx hy hj
  ipra_enter [ht] with [hb,hk,h] using [subst_shape,subst_linear,subst_tested]
  ipra_rw [(local_form _ _ _ _ _ _ _ _ _ _ _ hb).eqSymm]
  exact side_at h ht hk

theorem both (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] shape B N (p*p) y)
    (hx : Γ ⊢[PRAAx] integral X N) (hy : Γ ⊢[PRAAx] integral Y N)
    (h : Γ ⊢[PRAAx] onColumns H (coordinate B B.first) (coordinate B B.second) p i f N z y X) :
    Γ ⊢[PRAAx] onColumns H (coordinate B B.first) (coordinate B B.second) p i f N z y
      (rightMap X Y N N N) := by
  ipra_enter [hj,hl] with [hp,hb,hx,hy,h] using [Fermat.subst_prime,subst_shape,
    subst_integral,subst_onColumns,subst_rightMap,subst_column,subst_products,subst_atPlaces]
  refine .andI (one_side _ _ hp hb hx hy hj ?_) (one_side _ _ hp hb hx hy hj ?_)
  · ipra_enter [ht] with [hl,h] using [subst_orthogonal,subst_column,subst_onColumns]
    exact (both_at h ht hl).andE₁
  · ipra_enter [ht] with [hl,h] using [subst_orthogonal,subst_column,subst_onColumns]
    exact (both_at h ht hl).andE₂

#print axioms both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborGeneratorClosure
