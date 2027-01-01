import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianKroneckerRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClasses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortExpansion

/-! # Testing span on the marked filling columns

Tensoring with the class matrix preserves the expansion of the
increasing polynomials. The copies of the coefficient matrix span
all the marked coordinates, so only the compressed action on these
coordinates needs a rank bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank subst_rank rank_bound)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianTranslatedNonconstant (recode subst_recode)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape)
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open SpreadNeighborKronecker (kron subst_kron kron_rank copies_rank compressed_span)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalReferenceGram (count selected full)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} (D d : PTm n)

theorem expansion_agrees (hs : Γ ⊢[PRAAx] searchResult D d) :
    Γ ⊢[PRAAx] coefficientAgreement (expanded D d) (increasing D d)
      (retainedFillingCount D d) (width D d) := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hs] using [subst_searchResult,subst_expanded,subst_increasing,subst_cell,subst_recode]
  exact expansion _ _ _ _ hs hi hj

def markedClassMap (H a c : PTm n) :=
  let b := retainedFillingCount D d
  let k := count D d
  kron H (matrix (selected D d) b k) a b c k

theorem candidate_rank (H a c b : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hb : Γ ⊢[PRAAx] le one b) (eq : Γ ⊢[PRAAx] retainedFillingCount D d ≐ b)
    (hk : Γ ⊢[PRAAx] le one (count D d)) :
    Γ ⊢[PRAAx] rank (kron H (increasing D d) a b c (width D d)) (b*a) (width D d*c) ≐
      rank (markedClassMap D d H a c) (b*a) (count D d*c) := by
  ipra_rw [← eq] using [subst_rank,subst_kron]
  exact copies_rank H a c (le_congr (.eqRefl _) eq.eqSymm hb) (expansion_agrees D d hs)
    (class_span D d c hs hk)

/-- One nonzero coefficient in the class matrix retains the rank of
the marked filling matrix. No rank assumption on the other rows of
the class matrix is needed. -/
theorem candidate_lower {H a c b h j : PTm n}
    (hs : Γ ⊢[PRAAx] searchResult D d) (data : Γ ⊢[PRAAx] full D d)
    (hb : Γ ⊢[PRAAx] le one b) (eq : Γ ⊢[PRAAx] retainedFillingCount D d ≐ b)
    (hh : Γ ⊢[PRAAx] lt h a) (hj : Γ ⊢[PRAAx] lt j c)
    (nz : Γ ⊢[PRAAx] neg (recode (cell H h j) ≐ qzero)) :
    Γ ⊢[PRAAx] le (count D d) (rank (kron H (increasing D d) a b c (width D d)) (b*a) (width D d*c)) := by
  ipra_cases lt_or_le zero (count D d) as [hk,empty] with [hs,data,hb,eq,hh,hj,nz]
  · refine le_congr (.eqRefl _) (candidate_rank D d H a c b hs hb eq hk).eqSymm ?_
    ipra_rw [← eq] using [subst_rank]
    exact kron_rank hh hj nz (matrix_shape _ _ _) data.andE₂.andE₂
  · exact le_trans empty (zero_le _)

theorem candidate_span (H Q a c b v : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hb : Γ ⊢[PRAAx] le one b) (eq : Γ ⊢[PRAAx] retainedFillingCount D d ≐ b)
    (hv : Γ ⊢[PRAAx] le one v) :
    let R := b*a
    let N := count D d*c
    let L := markedClassMap D d H a c
    let W := width D d*c
    (Γ ⊢[PRAAx] rank (rightMap Q L v R N) v N ≐ v) →
    (Γ ⊢[PRAAx] rank (transpose (rightMap Q (kron H (increasing D d) a b c (width D d)) v R W) v W) W v ≐ v) := by
  intro R N L W onto
  have hN : Γ ⊢[PRAAx] le one N :=
    le_trans hv (le_congr onto (.eqRefl _) (rank_bound _ _ _))
  have hk := OrderTactics.one_le_of_mul_left hN
  have hrows := le_congr (.eqRefl _) eq.eqSymm hb
  have h : Γ ⊢[PRAAx] rank (rightMap Q L v (retainedFillingCount D d*a) N) v N ≐ v := by
    ipra_rw [eq] using [subst_rank,subst_rightMap]
    exact onto
  unfold R
  ipra_rw [← eq] using [subst_rank,subst_transpose,subst_rightMap,subst_kron]
  exact compressed_span H a c Q v hrows (expansion_agrees D d hs) (class_span D d c hs hk) h

#print axioms expansion_agrees
#print axioms candidate_rank
#print axioms candidate_lower
#print axioms candidate_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
