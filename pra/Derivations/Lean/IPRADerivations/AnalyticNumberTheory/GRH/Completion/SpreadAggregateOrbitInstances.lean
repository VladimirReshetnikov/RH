import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextProjection

/-! Recover the bounded block test in a maximal family from the separate scalar comparisons at every term index. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RationalArgmin (left)
open RationalGaussianEmbedding (scalarZero)
open RationalSupMetric (numeratorOf)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadMatrixCompression (energy)
open SpreadOrthogonalProjector (gram)
open SpreadGramError (deviation)
open SpreadTranslatedTable (translate subst_translate)
open TerminalContext (Consistent all_of_instances)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

private def test (Y v d A H : PTm n) : BFm n :=
  let q := qsub (naturalPoint d) (energy (deviation (gram Y v d) d (A*H) H) d d)
  .and (.eq (left (sndT q) scalarZero) (left scalarZero (sndT q)))
    (.le (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos)

theorem blocks_of_instances (T : PTm 3) (G v d y A H : PTm n)
    (max : Maximal Consistent Ω)
    (a : ∀ g : PTm n, lt g G ∈ Ω → error (translate T v d g y) v d A H ∈ Ω) :
    blocks T G v d y A H ∈ Ω := by
  let Y := translate T (Syn.shift v) (Syn.shift d) (var 0) (Syn.shift y)
  refine all_of_instances (test Y (Syn.shift v) (Syn.shift d) (Syn.shift A) (Syn.shift H)) G max ?_
  intro g hg
  change (error Y (Syn.shift v) (Syn.shift d) (Syn.shift A) (Syn.shift H)).subst (Syn.inst g) ∈ Ω
  simpa only [Y,subst_error,subst_translate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using a g hg

#print axioms blocks_of_instances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
