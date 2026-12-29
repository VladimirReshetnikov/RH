import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPointRow
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowPrecision

/-! # Pointwise precision for residue traces

The error bound uses the kernel of the fixed radical test and the
target row. The list of local pieces may be chosen after computing
this bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 23700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open RationalDivision (subtract subst_subtract)
open RationalGaussianEmbedding (embed subst_embed)
open RationalInnerInverse (rowScale subst_rowScale inRows inRows_at_scale)
open RationalMatrixAlgebra (smallEntries smallRow)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m N x D T j : PTm n}

def pointScale (p m D : PTm n) :=
  let M := Tuple.total p m one
  rowScale (radicalGram p m) D M M one

def pointError (F V H : PTm 2) (p m N x D T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift p) (Syn.shift m) one) ⟶
    bounded (embed (subtract (cell (Syn.shift D) zero (var 0))
      (pointSum F V H (Syn.shift p) (Syn.shift m) (tupleDual (Syn.shift p) (Syn.shift m) (var 0))
        (Syn.shift N) (Syn.shift x)))) one (Syn.shift T))

ipra_subst pointScale [subst_rowScale,subst_radicalGram,Tuple.subst_total]
ipra_subst pointError [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_bounded,subst_embed,
  subst_subtract,subst_cell,subst_pointSum,subst_tupleDual]

theorem pointError_at (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] pointError F V H p m N x D T)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] bounded (embed (cell (matSub D (pointRow F V H p m N x) one (Tuple.total p m one))
      zero j)) one T := by
  ipra_rw [matSub_at _ _ _ _ _ _ (le_refl one) hj,pointRow_at F V H N x hf hj]
    using [subst_bounded,subst_embed,subst_subtract]
  ipra_elim h at j with [hj] using [pointError,Tuple.subst_total,subst_bounded,subst_embed,
    subst_subtract,subst_cell,subst_pointSum,subst_tupleDual]

theorem pointError_entries (hf : Γ ⊢[PRAAx] field p m) (h : Γ ⊢[PRAAx] pointError F V H p m N x D T) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] smallEntries (matSub D (pointRow F V H p m N x) one M) one M one T := by
  dsimp only [smallEntries,smallRow]
  ipra_enter [hi,hj] with [hf,h] using [subst_field,subst_pointError,subst_bounded,subst_embed,
    subst_cell,subst_matSub,subst_pointRow,Tuple.subst_total]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_bounded,subst_embed,subst_cell]
  exact pointError_at hf h hj

theorem inRows_of_pointError (hf : Γ ⊢[PRAAx] field p m)
    (v : Γ ⊢[PRAAx] residueList F V H p m N x)
    (h : Γ ⊢[PRAAx] pointError F V H p m N x D (pointScale p m D)) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) D M M one :=
  inRows_at_scale (pointRow_rows hf v) (pointError_entries hf h)

#print axioms pointError_at
#print axioms pointError_entries
#print axioms inRows_of_pointError

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
