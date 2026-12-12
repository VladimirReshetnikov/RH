import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussSilent

/-! Expand a polar row of one trace form against arbitrary input
digits. The second contraction uses the transpose. This works for
the original integral matrices, with no division by two. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_parts (F G H : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 F (var 0) (Syn.shift x) ≐
        inst2 G (var 0) (Syn.shift y)+inst2 H (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] ap2 (sumF F) N x ≐ ap2 (sumF G) N y+ap2 (sumF H) N z := by
  ipra_binduct_upto N
  · ipra_rw* [sum_zero,zero_add]
  · ipra_step [ih,hi]
    ipra_rw* [sum_succ']
    exact (congrAdd ih (h.allOpen.wk2.impE hi)).eqTrans (by unfold Syn.shift; ipra_ring)

def transposed : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residue (cell (fstT a) (var 0) (sndT a)) (fstT b) * digit (fstT b) (sndT b) (var 0)

def backward (A q d v i : PTm n) := ap2 (sumF transposed) d (rowData A q v i)
def both (A q d v i : PTm n) := linear A q d v i + backward A q d v i

def swapBody : PTm 3 :=
  let A := fstT (fstT (var 2))
  let b := sndT (var 2)
  let q := fstT b
  let v := fstT (sndT b)
  let h := sndT (sndT b)
  digit q v (var 0) * (residue (cell A (var 0) (var 1)) q * digit q h (var 1))

ipra_subst backward [subst_rowData]
ipra_subst both [subst_linear,subst_backward]

theorem transposed_at (A q v i j : PTm n) :
    Γ ⊢[PRAAx] inst2 transposed j (rowData A q v i) ≐ residue (cell A j i) q*digit q v j := by
  ipra_eval [transposed,rowData,subst_cell,subst_residue,subst_digit]

theorem swap_at (A q d v h i j : PTm n) :
    Γ ⊢[PRAAx] inst3 swapBody j i (pairData A q d v h) ≐
      digit q v j*(residue (cell A j i) q*digit q h i) := by
  ipra_eval [swapBody,pairData,subst_cell,subst_residue,subst_digit]

theorem by_row (A q d v h j : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB swapBody) j (pairT d (pairData A q d v h)) ≐
      inst2 productBody j (pairData A q d v h) := by
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_body_at _ _ _ _ _ _).eqSymm)
  apply sum_scale_bounded
  ipra_enter [_hi] using [subst_pairData,subst_rowData,subst_digit]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,swap_at,coefficient_at]

theorem by_column (A q d v h i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB swapBody) i (pairT d (pairData A q d v h)) ≐
      digit q h i*backward A q d v i := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_scale_bounded
  ipra_enter [_hj] using [subst_pairData,subst_rowData,subst_digit]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,swap_at,transposed_at]
  ipra_ring

theorem swap (A q d v h : PTm n) :
    Γ ⊢[PRAAx] pairing A q d v h ≐ ap2 (sumF (pB swapBody)) d (pairT d (pairData A q d v h)) := by
  refine Prf.eqTrans ?_ (fubini _ _ _ _)
  apply sum_congr_bounded
  ipra_enter [_hj] using [subst_pairData]
  exact (by_row _ _ _ _ _ _).eqSymm

#print axioms swap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
