import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedRow

/-! Commute the weighted response sums before estimating them.
A column of the resulting grid is exactly its own squared Weyl
length times the corresponding coefficient mass. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFiniteSumSquaredNorm (normBody norm_term)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFubini (row column rowBody columnBody rowSumBody columnSumBody
  row_sum_at column_entry columnFirst)
open GaussianRationalL1 (qL1)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalRightMapRank (rightMap)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (realBody real_sum embedBody)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open TerminalGoodProjectionNorm (groupEntry)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalWeightedRow (mass energy cost cost_at row_bound)
open private embedded_sum_real from IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianGridSumSquaredNorm
open private unit_norm_at row_energy_read from
  IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "rsum" => RationalFiniteSum.sum
local notation "w" => (one : PTm 2)

def grid : PTm 3 := embed cost

def total (A C b X : PTm n) := fstT (columnFirst grid b X (pairT A C))

ipra_subst total

theorem row_cost (A C i X : PTm n) :
    Γ ⊢[PRAAx] fstT (row grid i X (pairT A C)) ≐ energy A C i X := by
  have body : rowBody grid = embedBody (rowBody cost) := by
    simp only [rowBody,grid,embedBody,subst_embed]
  simpa only [row,body,energy] using embedded_sum_real (Γ := Γ) (rowBody cost) X (pairT i (pairT A C))

theorem column_cost (A C j b : PTm n) :
    Γ ⊢[PRAAx] fstT (column grid j b (pairT A C)) ≐
      multiply (qL1 (cell C j zero)) (diagonalValue w A b zero j) := by
  have body : columnBody grid = embedBody (columnBody cost) := by
    simp only [columnBody,grid,embedBody,subst_embed]
  let d := pairT A (pairT zero (pairT j j))
  let S := TerminalRowGramDiagonal.normBody w
  let P := qL1 (cell C j zero)
  unfold column
  rw [body]
  refine (embedded_sum_real _ _ _).eqTrans (Prf.eqTrans ?_ (sum_homogeneous S b P d))
  refine RationalFiniteSum.sum_ext (columnBody cost) (scaledBody S) b (pairT j (pairT A C)) (pairT P d) ?_
  dsimp only [d,P]
  ipra_enter [hu]
  ipra_scope u sh Δ shifting [A,C,j]
  let d' := pairT A' (pairT zero (pairT j' j'))
  let P' := qL1 (cell C' j' zero)
  have left := (column_entry (Γ := Δ) cost u j' (pairT A' C')).eqTrans (cost_at A' C' u j')
  have right := (scaled_term (Γ := Δ) S u P' d').eqTrans
    (multiply_congr (.eqRefl _) (unit_norm_at A' j' u))
  exact rationalEq_congr left.eqSymm right.eqSymm (.eqRefl _)

theorem weighted (A C b X : PTm n) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (rightMap A C b X one) b zero zero)
      (multiply (mass C X) (total A C b X)) := by
  let R := realBody (rowSumBody grid)
  let z := pairT X (pairT A C)
  have hom := sum_homogeneous (Γ := Γ) R b (mass C X) z
  have concat := (real_sum (Γ := Γ) (rowSumBody grid) b z).eqSymm.eqTrans
    (congrFst (GaussianRationalFubini.fubini grid b X (pairT A C)))
  refine rationalLE_congr (row_energy_read A C b X) (hom.eqTrans (multiply_congr (.eqRefl _) concat)) ?_
  refine RationalFiniteSum.sum_monotone (normBody (rowSumBody groupEntry)) (scaledBody R)
    b z (pairT (mass C X) z) ?_
  dsimp only [z]
  ipra_enter [hi] using [norm_term]
  ipra_scope i sh Δ shifting [A,C,X]
  let z' := pairT X' (pairT A' C')
  have l := qnormSq_congr (row_sum_at (Γ := Δ) groupEntry i X' (pairT A' C'))
  rw [GaussianRationalFubini.row_sum_body_at] at l
  have read : Δ ⊢[PRAAx] RationalFiniteSum.term R i z' ≐ energy A' C' i X' := by
    simpa only [R,realBody,RationalFiniteSum.term,inst2,
      subst_fstT] using (congrFst (row_sum_at (Γ := Δ) grid i X' (pairT A' C'))).eqTrans
        (row_cost A' C' i X')
  have r := (scaled_term (Γ := Δ) R i (mass C' X') z').eqTrans (multiply_congr (.eqRefl _) read)
  exact rationalLE_congr l.eqSymm r.eqSymm (row_bound A' C' i X').andE₂.andE₂

#print axioms column_cost
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGrid

namespace LeanProofs.IPRA.Analysis.GaussianWeightedGrid

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGrid
  (grid total subst_total row_cost column_cost weighted)

end LeanProofs.IPRA.Analysis.GaussianWeightedGrid
