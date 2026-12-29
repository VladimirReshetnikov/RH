import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShiftedRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueGenerators

/-! # Ordinary query determinants from finite residue expansions

The supply guard provides the field hypotheses for the residue tests.
Given both generator cuts and their mean restrictions, it suffices
to expand each required shifted difference in residue factors at
each tensor slot. -/

set_option autoImplicit false
set_option maxHeartbeats 3280000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (residueGenerators residueGenerator_rows)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness) (F V H : PTm 2)

def queryResidueExpansions (K T K' T' k : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  residueGenerators F V H a.q a.p a.d a.f a.m b.m
    a.basis a.reader a.metric K T a.target b.basis b.reader b.metric K' T' b.target k

theorem query_shiftedRows_of_residues {K T K' T' k : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (exp : Γ ⊢[PRAAx] queryResidueExpansions q w w' F V H K T K' T' k) :
    Γ ⊢[PRAAx] queryShiftedRows q w w' K T K' T' k := by
  have fields := query_span_fields q w.projection.span guard
  dsimp only [queryResidueExpansions] at exp
  exact residueGenerator_rows fields.andE₁ fields.andE₂.andE₁ exp

theorem query_determinants_of_residues (u u' : RegularWitness) (I J : PTm 2) (i j x y : PTm 1)
    {K T S e K' T' S' e' c δ X L W R : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q u K T S e c δ)
    (cut' : Γ ⊢[PRAAx] queryGenerator q u' K' T' S' e' c δ)
    (l : Γ ⊢[PRAAx] queryMean q u w I i x K e X L)
    (t : Γ ⊢[PRAAx] queryMean q u' w' J j y K' e' W R)
    (exp : Γ ⊢[PRAAx] queryResidueExpansions q u u' F V H K T K' T'
      (markedProjection q w).columns) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest I i x) a.columns)
        (determinant (b.projectedTest J j y) b.columns) :=
  query_determinants_of_generators q w w' u u' I J i j x y guard cut cut' l t
    (query_generatorRows_of_shifted q u u' guard
      (query_shiftedRows_of_residues q u u' F V H guard exp))

#print axioms query_shiftedRows_of_residues
#print axioms query_determinants_of_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
