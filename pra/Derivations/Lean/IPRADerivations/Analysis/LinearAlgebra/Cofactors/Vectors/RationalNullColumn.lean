import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Vectors.GaussianRationalAnnihilatorVector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! A deficient rational matrix produces a rational null column
with a specified coordinate equal to one. The free coordinate
survives taking real parts, so no choice of a real or imaginary
component and no division by a free parameter are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseKernel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalAnnihilatorVector (vector freeColumn input free_correct selected_one original_null_rows)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at scalarDot)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowElimination (dotBody dotData dot_body_at rowDot null_at)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open RationalGaussianEmbedding (embed embed_one embed_zero embed_congr embed_multiply embed_recode)
open RationalGaussianRealPart (realBody embedBody real_product real_sum embed_sum real_zero)
open RationalRowSpanGaussianEmbedding (matrix_lookup matrix_shape)
open RationalSquareComposition (lift mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 := fstT (entry (var 2) (var 0))
def real (V m : PTm n) := table body m m V
def column (A m : PTm n) := real (vector (lift A m) m m) m
def position (A m : PTm n) := freeColumn (lift A m) m m
def deficient (A m : PTm n) := lt (rank (lift A m) m m) m

ipra_subst real
ipra_subst column
ipra_subst position
ipra_subst deficient

theorem real_at (V m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (real V m) i j ≐ fstT (entry V i) := by
  refine (table_lookup body m m V i j hi hj).eqTrans ?_
  ipra_eval [body]

private theorem term (A V m i j k : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] embed (fstT (inst2 dotBody k (dotData (lift A m) V i))) ≐
      inst2 scalarBody k (scalarData (lift A m) (lift (real V m) m) i j) := by
  have x := matrix_lookup A m m i k hi hk
  have y := (matrix_lookup (real V m) m m k j hk hj).eqTrans (embed_congr (real_at V m k j hk hj))
  have row := (dot_body_at (lift A m) V i k (Γ := Γ)).eqTrans
    ((qmul_congr x (.eqRefl _)).eqTrans (qmul_commutative _ _))
  exact (embed_congr ((congrFst row).eqTrans (real_product _ _))).eqTrans
    ((embed_multiply _ _).eqTrans ((qmul_commutative _ _).eqTrans ((qmul_congr x.eqSymm y.eqSymm).eqTrans
      (scalar_body_at _ _ _ _ _).eqSymm)))

theorem projection (A V m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (fstT (rowDot (lift A m) m V i)) ≐
      cell (mul (lift A m) (lift (real V m) m) m) i j := by
  refine (embed_congr (real_sum dotBody m (dotData (lift A m) V i))).eqTrans
    ((embed_sum _ _ _).eqTrans (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi,hj] using [embedBody,realBody,inst2]
  ipra_scope k sh Δ shifting [A,V,m,i,j]
  exact term A' V' m' i' j' k hi hj hk

theorem hit (A m : PTm n) (h : Γ ⊢[PRAAx] deficient A m) :
    Γ ⊢[PRAAx] lt (position A m) m ⋏ embed (cell (column A m) (position A m) zero) ≐ qone := by
  have inp : Γ ⊢[PRAAx] input (lift A m) m m := .andI (matrix_shape A m m) h
  have here := (free_correct _ _ _ inp).andE₁
  have hm := le_trans (Common.one_le_succ _) here
  have sel := (selected_one _ _ _ inp).eqTrans embed_one.eqSymm
  exact .andI here ((embed_congr ((real_at _ _ _ _ here hm).eqTrans
    ((congrFst sel).eqTrans (fst_pair _ _)))).eqTrans ((embed_recode _).eqTrans embed_one))

theorem vanishes (A m i : PTm n) (h : Γ ⊢[PRAAx] deficient A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (mul (lift A m) (lift (column A m) m) m) i zero ≐ qzero := by
  have inp : Γ ⊢[PRAAx] input (lift A m) m m := .andI (matrix_shape A m m) h
  have row := null_at _ _ _ _ _ (original_null_rows _ _ _ inp) hi
  exact (projection A _ m i zero hi (le_trans (Common.one_le_succ _) hi)).eqSymm.eqTrans
    ((embed_congr ((congrFst row).eqTrans real_zero)).eqTrans embed_zero)

#print axioms hit
#print axioms vanishes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseKernel

namespace LeanProofs.IPRA.Analysis.RationalNullColumn

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseKernel
  (body real column position deficient subst_real subst_column subst_position subst_deficient
    real_at projection hit vanishes)

end LeanProofs.IPRA.Analysis.RationalNullColumn
