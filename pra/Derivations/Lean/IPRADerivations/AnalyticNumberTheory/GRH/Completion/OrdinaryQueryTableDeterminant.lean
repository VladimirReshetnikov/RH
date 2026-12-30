import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShiftedRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotSpanModel

/-! # Comparing the projected determinants by fixed multiplication tables

The same tables and character data serve every degree tested by
the query. The generator cuts provide preservation of each second
factor on the two selected spans. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 45800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (slotTests slotModel_of_span)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalMatrixAverages (testTables)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness) (U V C D E F : PTm 2)

def queryTableComparison (K T K' T' M x y z d e f : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  testTables U C D E F M x z d e f a.target a.metric K T ⋏
  testTables V C D E F M y z d e f b.target b.metric K' T' ⋏
  slotTests U V a.q a.p a.d a.f a.m b.m a.basis a.reader a.target b.basis b.reader b.target M x y

theorem query_shiftedRows_of_tables (k : PTm 1)
    {K T S e K' T' S' e' c δ M x y z a b f : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q w K T S e c δ)
    (cut' : Γ ⊢[PRAAx] queryGenerator q w' K' T' S' e' c δ)
    (cmp : Γ ⊢[PRAAx] queryTableComparison q w w' U V C D E F K T K' T' M x y z a b f) :
    Γ ⊢[PRAAx] queryShiftedRows q w w' K T K' T' k := by
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  dsimp only [queryTableComparison] at cmp
  have l := slotModel_of_span (markedProjection q w).span hq hp cut.andE₂.andE₂ cmp.andE₁
  have r := slotModel_of_span (markedProjection q w').span hq hp cut'.andE₂.andE₂ cmp.andE₂.andE₁
  exact slotTests.generatorRows k fields.andE₁ hp l r cmp.andE₂.andE₂

theorem query_determinants_of_tables (u u' : RegularWitness) (I J : PTm 2) (i j x y : PTm 1)
    {K T S e K' T' S' e' c δ X L W R M x' y' z d g f : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (cut : Γ ⊢[PRAAx] queryGenerator q u K T S e c δ)
    (cut' : Γ ⊢[PRAAx] queryGenerator q u' K' T' S' e' c δ)
    (l : Γ ⊢[PRAAx] queryMean q u w I i x K e X L)
    (t : Γ ⊢[PRAAx] queryMean q u' w' J j y K' e' W R)
    (cmp : Γ ⊢[PRAAx] queryTableComparison q u u' U V C D E F K T K' T' M x' y' z d g f) :
    let a := markedProjection q w
    let b := markedProjection q w'
    Γ ⊢[PRAAx] a.columns ≐ b.columns ⋏
      rationalEq (determinant (a.projectedTest I i x) a.columns)
        (determinant (b.projectedTest J j y) b.columns) :=
  query_determinants_of_generators q w w' u u' I J i j x y guard cut cut' l t
    (query_generatorRows_of_shifted q u u' guard
      (query_shiftedRows_of_tables q u u' U V C D E F (markedProjection q w).columns guard cut cut' cmp))

#print axioms query_shiftedRows_of_tables
#print axioms query_determinants_of_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
