import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! The reference table has the entries of the padded rational basis.
Consequently independence of that basis gives the actual rank test. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape subst_shape)
open RationalConstantMatrix (segment subst_segment)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed embed_congr subst_embed)
open RationalGaussianProduct (embeds embedRow)
open RationalPaddedBasis (completed subst_completed top embedded_bottom embedded_auxiliary gaussian_rank)
open TerminalReferenceGram (reference_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F u T D X o r v L Y p j : PTm n}

theorem unit_cell (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) (redirect T D))
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one)))
    (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v)
    (hp : Γ ⊢[PRAAx] lt p (X+v)) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] embed (cell (completed Y X r v) p j) ≐
      cell (unitTable (pool F one L u) T D X v r o) p j := by
  ipra_cases lt_or_le j r as [first,last] with [h,s,hr,hv,hp,hj]
  · refine Prf.eqTrans ?_ (unit_first _ _ _ _ hp hv first).eqSymm
    ipra_cases lt_or_le p X as [up,dn] with [h,s,hv,hp,first]
    · exact (embed_congr (top Y v up first hv)).eqTrans (unit_top h s first up).eqSymm
    · exact (embedded_bottom Y hp dn first hv).eqTrans (unit_bottom h s first dn).eqSymm
  · exact (embedded_auxiliary Y hp hj last).eqTrans (unit_tail o h hp hj hr last).eqSymm

theorem unit_embeds (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) (redirect T D))
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one)))
    (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] embeds (completed Y X r v) (unitTable (pool F one L u) T D X v r o) (X+v) v := by
  unfold embeds embedRow
  ipra_enter [hp,hj] with [h,s,hr,hv] using [subst_embed,subst_cell,subst_completed,
    subst_unitTable,subst_pool,subst_redirect,subst_unitLookup,subst_stores,subst_segment]
  exact unit_cell h s hr hv hp hj

theorem unit_rank (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) (redirect T D))
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one)))
    (hr : Γ ⊢[PRAAx] le one r) (hv : Γ ⊢[PRAAx] le r v)
    (hy : Γ ⊢[PRAAx] fullColumns Y X r) :
    Γ ⊢[PRAAx] rank (unitTable (pool F one L u) T D X v r o) (one*(X+v)) v ≐ v := by
  have sh : Γ ⊢[PRAAx] shape (unitTable (pool F one L u) T D X v r o) (one*(X+v)) v :=
    reference_shape _ _ _ _ _ _ _ _ _ _ _
  ipra_rw [one_mul (X+v)] at sh using [subst_shape]
  ipra_rw [one_mul (X+v)] using [subst_rank]
  exact gaussian_rank hv hy sh (unit_embeds h s hr hv)

#print axioms unit_cell
#print axioms unit_embeds
#print axioms unit_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
