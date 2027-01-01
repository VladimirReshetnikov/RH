import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramDualTransfer
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedApproximation

/-! # Rank and inverse height of a sample with a nearby bounded dual

A single approximate dual of the reference works for every sufficiently
close sample. Both the required precision and the inverse height bound
depend only on the two entry bounds, the error scale and the dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianScalarIdentityDeterminant (identityTable)
open TerminalGeneratorFilling (rect subst_rect at_cell)
open TerminalRowGramVariation (entriesBounded entriesClose rowBound rowClose)
open TerminalRowMinorGram (crossGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Z Y b m H E B R : PTm n}

theorem sample_bounds (hr : Γ ⊢[PRAAx] le one R) (read : Γ ⊢[PRAAx] rect Z Y b m E B R) :
    Γ ⊢[PRAAx] entriesBounded Y b m B ⋏ entriesClose Y Z b m E R := by
  refine .andI ?_ ?_
  · unfold entriesBounded rowBound
    ipra_enter [hi,hj] with [read] using [subst_rect,subst_cell]
    exact (at_cell read hi hj).andE₂
  · unfold entriesClose rowClose
    ipra_enter [hi,hj] with [hr,read] using [subst_rect,subst_cell]
    exact distance_symmetric _ _ _ _ hr (at_cell read hi hj).andE₁

theorem sample_of_dual (hb : Γ ⊢[PRAAx] le one b) (s : Γ ⊢[PRAAx] shape Y b m)
    (x : Γ ⊢[PRAAx] entriesBounded X b m H)
    (near : Γ ⊢[PRAAx] entryDistances (crossGram one X Z b m zero) (identityTable m)
      m one (two*tolerance m))
    (hd : Γ ⊢[PRAAx] le (dualDemand b m H E) R)
    (read : Γ ⊢[PRAAx] rect Z Y b m E B R) :
    Γ ⊢[PRAAx] (rank Y b m ≐ m) ⋏
      le (TerminalReferenceGram.height Y b m) (framePrice b m B (dualDenominator b m H)) := by
  have a := sample_bounds (le_trans (Common.one_le_succ _) hd) read
  have low := dual_floor hb x (dual_transfer x near hd a.andE₂)
  exact .andI (GaussianGramRank.rank_of_lower s low.andE₁ low.andE₂)
    (height_from_determinant _ _ _ _ _ a.andE₁ low.andE₁ low.andE₂)

#print axioms sample_bounds
#print axioms sample_of_dual

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
