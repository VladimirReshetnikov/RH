import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMassMaskRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedColumn

/-! # Read both mask rows at a selected chart code

The masks depend on the chart and the matrix code. The weight
parameter is used only to read the entries of the shared column. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 27600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalFiberSum (columnWeight columnWeight_at readsMask)
open RationalMatrixAlgebra (condVal_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x v j : PTm n}

theorem massRow_reads_target (H : PTm 2) (h N W : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m))
    (on : Γ ⊢[PRAAx] massGate F G B p a m L x (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) j ≐ one) :
    let z := fstT (rem v (pieceLimit p a m))
    Γ ⊢[PRAAx] readsMask (massRow F G B H false) (targetMask H) (rawWeight columnWeight)
      (v * massWidth p a m + j) N (massData p a m h L x)
      (keyArgs p a m h z j L x W) W := by
  dsimp only [readsMask,Bit]
  ipra_enter [_hk] with [hj,on] using [subst_inst3,subst_inst2,subst_cell,subst_massData,
    subst_massWidth,subst_massGate,subst_keyArgs,subst_fstT,subst_pieceLimit,subst_ap2]
  ipra_scope k sh Δ shifting [p,a,m,h,L,x,v,j,W]
  let z := fstT (rem v' (pieceLimit p' a' m'))
  let y := j'
  refine .andI ?_ (.andI (targetMask_cases H _ _ _ _ _ _ _ _ _ _) ?_)
  · exact ipra_chain [massRow_target F G B H p' a' m' h' L' x' v' j' k hj, condVal_one on,
      targetMask_at H p' a' m' h' z y L' x' zero k,
      ← targetMask_at H p' a' m' h' z y L' x' W' k]
  exact (rawWeight_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (columnWeight_at W' k)

theorem massRow_reads_source (H : PTm 2) (h N W : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m))
    (on : Γ ⊢[PRAAx] massGate F G B p a m L x (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) j ≐ one) :
    let z := fstT (rem v (pieceLimit p a m))
    Γ ⊢[PRAAx] readsMask (massRow F G B H true) (sourceMask H) (rawWeight columnWeight)
      (v * massWidth p a m + j) N (massData p a m h L x)
      (keyArgs p a m h z (orbitMinimum (pieceModulus p a) m j) L x W) W := by
  dsimp only [readsMask,Bit]
  ipra_enter [_hk] with [hj,on] using [subst_inst3,subst_inst2,subst_cell,subst_massData,
    subst_massWidth,subst_massGate,subst_keyArgs,subst_fstT,subst_pieceLimit,subst_ap2,
    subst_orbitMinimum,subst_pieceModulus]
  ipra_scope k sh Δ shifting [p,a,m,h,L,x,v,j,W]
  let z := fstT (rem v' (pieceLimit p' a' m'))
  let y := orbitMinimum (pieceModulus p' a') m' j'
  refine .andI ?_ (.andI (sourceMask_cases H _ _ _ _ _ _ _ _ _ _) ?_)
  · exact ipra_chain [massRow_source F G B H p' a' m' h' L' x' v' j' k hj, condVal_one on,
      sourceMask_at H p' a' m' h' z y L' x' zero k,
      ← sourceMask_at H p' a' m' h' z y L' x' W' k]
  exact (rawWeight_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (columnWeight_at W' k)

#print axioms massRow_reads_target
#print axioms massRow_reads_source

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
