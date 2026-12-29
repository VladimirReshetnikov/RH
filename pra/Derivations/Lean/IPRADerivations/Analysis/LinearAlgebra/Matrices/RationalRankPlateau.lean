import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualRankImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct
import IPRADerivations.Core.Search

/-! # A bounded plateau for matrices with a common row count

Search for the first i such that rank(i+1) ≤ i. There is a hit by m,
and a miss at the previous position implies i ≤ rank(i). Thus even
for a nonmonotone family it suffices to check inclusion of column spaces
at this single index. Both the matrices and their widths may depend on i. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalRankPlateau

open_ipra
open RationalIndependentColumns
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subst_absorbRank)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m : PTm n}

def rankAt (F cols : PTm 2) (G m x i : PTm n) :=
  selectedRank G (inst2 F i x) m (inst2 cols i x)

ipra_subst rankAt [selectedRank,subst_absorbRank,subst_inst2]

private def trial (F cols : PTm 2) : PTm 2 :=
  monus (rankAt F cols (fstT (var 1)) (fstT (sndT (var 1)))
    (sndT (sndT (var 1))) (succ (var 0))) (var 0)

private theorem trial_at (F cols : PTm 2) (G m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (trial F cols) i (pairT G (pairT m x)) ≐
      monus (rankAt F cols G m x (succ i)) i := by
  ipra_eval [trial,subst_rankAt]

def index (F cols : PTm 2) (G m x : PTm n) :=
  Search.mu (trial F cols) (succ m) (pairT G (pairT m x))

ipra_subst index [Search.mu,subst_ap2,subst_pairT]

private theorem index_le_rank (F cols : PTm 2) (G m x : PTm n) :
    let i := index F cols G m x
    Γ ⊢[PRAAx] le i (rankAt F cols G m x i) := by
  intro i
  refine .orE (zero_or_succ i) (Common.le_of_eq_zero Prf.hyp0) ?_
  have hi : (i ≐ succ (pred i)) :: Γ ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp0
  have miss := Search.search_minimal (f := trial F cols) (N := succ m)
    (x := pairT G (pairT m x)) (i := pred i) (Common.pred_lt hi)
  ipra_rw [hi] using [subst_rankAt]
  refine .orE (lt_or_le (pred i) (rankAt F cols G m x (succ (pred i)))) Prf.hyp0 ?_
  exact .botE _ (miss.wk.impE ((trial_at F cols G m x (pred i)).eqTrans Prf.hyp0))

theorem index_spec (F cols : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    let i := index F cols G m x
    Γ ⊢[PRAAx] le i m ⋏ le (rankAt F cols G m x (succ i)) (rankAt F cols G m x i) := by
  intro i
  have top := (rank_dimensions (inst2 F (succ m) x) (inst2 cols (succ m) x) gs gp).andE₁
  have hit := Search.search_found (f := trial F cols) (N := succ m)
    (x := pairT G (pairT m x)) (i := m) ((trial_at F cols G m x m).eqTrans top)
    (le_refl (succ m))
  have bound : Γ ⊢[PRAAx] le (rankAt F cols G m x (succ i)) i :=
    (trial_at F cols G m x i).eqSymm.eqTrans hit.andE₂.andE₁
  exact .andI hit.andE₂.andE₂ (le_trans bound (index_le_rank F cols G m x))

theorem rank_eq (F cols : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (inc : let i := index F cols G m x
           Γ ⊢[PRAAx] le (rankAt F cols G m x i) (rankAt F cols G m x (succ i))) :
    let i := index F cols G m x
    Γ ⊢[PRAAx] rankAt F cols G m x i ≐ rankAt F cols G m x (succ i) :=
  le_antisymm inc (index_spec F cols x gs gp).andE₂

theorem fixes_next (F cols : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (fix : let i := index F cols G m x
           Γ ⊢[PRAAx] matEq
             (matMul (selectedProjector G (inst2 F (succ i) x) m (inst2 cols (succ i) x))
               (inst2 F i x) m m (inst2 cols i x)) (inst2 F i x) m (inst2 cols i x)) :
    let i := index F cols G m x
    Γ ⊢[PRAAx] matEq (matMul (selectedProjector G (inst2 F i x) m (inst2 cols i x))
      (inst2 F (succ i) x) m m (inst2 cols (succ i) x)) (inst2 F (succ i) x) m
        (inst2 cols (succ i) x) :=
  fixes_of_equal_rank gs gp fix (rank_eq F cols x gs gp (rank_of_fixed gs gp fix))

#print axioms index_spec
#print axioms rank_eq
#print axioms fixes_next

end LeanProofs.IPRA.Analysis.RationalRankPlateau
