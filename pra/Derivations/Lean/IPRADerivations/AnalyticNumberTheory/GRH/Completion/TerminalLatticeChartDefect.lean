import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSum

/-! An approximate local evaluation map suffices. When the defect
C X − Z C factors through G = L C by an integral map E, absorb it
into Z + E L once, independently of the iteration count. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qadd_congr)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (embed_congr embed_add)
open RationalMatrixProductDeterminant (product)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)
open TerminalIndexedMatrix (sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sumRow (A B D m i : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (Syn.shift i) (var 0) ≐ qadd (cell (Syn.shift B) (Syn.shift i) (var 0))
    (cell (Syn.shift D) (Syn.shift i) (var 0)))

def sumCells (A B D r m : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  sumRow (Syn.shift A) (Syn.shift B) (Syn.shift D) (Syn.shift m) (var 0))

def withError (C X Z E G r m : PTm n) :=
  sumCells (rightMap (matrix C r m) (matrix X m m) r m m)
    (rightMap (matrix Z r r) (matrix C r m) r r m)
    (rightMap (matrix E r m) (matrix G m m) r m m) r m

ipra_subst sumRow [subst_qadd,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst sumCells [subst_sumRow,Syn.subst_shift,Syn.shift_subst]
ipra_subst withError [subst_sumCells,subst_rightMap,subst_matrix]

theorem sum_at {A B D r m i j : PTm n} (h : Γ ⊢[PRAAx] sumCells A B D r m)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell A i j ≐ qadd (cell B i j) (cell D i j) := by
  ipra_specialize h at i as s with [hi] using [sumCells,subst_sumRow]
  ipra_elim s at j with [hj] using [sumRow,subst_qadd,subst_cell]

theorem absorb (G L C X Z E r m : PTm n)
    (h : Γ ⊢[PRAAx] withError C X Z E G r m) (g : Γ ⊢[PRAAx] recovers G L C r m) :
    Γ ⊢[PRAAx] intertwines C X (plus Z (rect E L r m r) r r) r m := by
  have t := trans (trans (multiply (refl (matrix E r m) r m) g)
    (symm (assoc _ _ _ _ _ _ _))) (multiply (symm (lift_rect _ _ _ _ _)) (refl _ _ _))
  unfold intertwines same sameRow
  ipra_enter [hi,hj] with [h,t] using [subst_withError,subst_same,subst_matrix,
    subst_rightMap,subst_plus,subst_rect]
  refine (sum_at h hi hj).eqTrans (Prf.eqTrans ?_ (embedded _ _ _ _ _ _ _ hi hj))
  exact (qadd_congr (embedded _ _ _ _ _ _ _ hi hj).eqSymm
    ((get t hi hj).eqTrans (embedded _ _ _ _ _ _ _ hi hj).eqSymm)).eqTrans
    ((embed_congr (distribute _ _ _ _ _ _ _ _ hi hj)).eqTrans (embed_add _ _)).eqSymm

theorem approximate (p G L C X Z E r m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] rows p C r m) (hz : Γ ⊢[PRAAx] integralMatrix p Z r)
    (hl : Γ ⊢[PRAAx] rows p L m r) (he : Γ ⊢[PRAAx] rows p E r m)
    (h : Γ ⊢[PRAAx] withError C X Z E G r m) (g : Γ ⊢[PRAAx] recovers G L C r m) :
    Γ ⊢[PRAAx] integralMatrix p (product G (walk X (unit m) m i) m) m :=
  bound _ _ _ _ _ _ _ _ i hp hc (plus_integral hp hz (compose p E L r m r hp he hl))
    hl (absorb _ _ _ _ _ _ _ _ h g) g

#print axioms absorb
#print axioms approximate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
