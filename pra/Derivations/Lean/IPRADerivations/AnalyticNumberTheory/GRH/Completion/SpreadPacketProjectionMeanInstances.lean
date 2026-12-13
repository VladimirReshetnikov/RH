import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLevels

/-! Use separate bounds at each term index of a maximal consistent family. The universal premise for the finite sum is recovered from a bounded comparison on the Gaussian code. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalArgmin (left)
open RationalGaussianEmbedding (scalarZero)
open RationalSupMetric (numeratorOf)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalFiniteSum (sum)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianPositiveRealArithmetic (positive subst_positive)
open TerminalContext (Consistent Uses close all_of_instances)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

private def nonnegative (x : PTm n) : BFm n :=
  .and (.eq (left (sndT x) scalarZero) (left scalarZero (sndT x)))
    (.le (numeratorOf (fstT x)).neg (numeratorOf (fstT x)).pos)

theorem uniform_mem (t : PTm 2) (N x u : PTm n) (max : Maximal Consistent Ω)
    (h : ∀ i : PTm n, lt i N ∈ Ω → positive (qsub u (inst2 t i x)) ∈ Ω) :
    positive (qsub (qmul (naturalPoint N) u) (sum t N x)) ∈ Ω := by
  let b := qsub (Syn.shift u) (inst2 t (var 0) (Syn.shift x))
  let F : Fm PTm n := .all (lt (var 0) (Syn.shift N) ⟶ positive b)
  have a : F ∈ Ω := by
    refine all_of_instances (nonnegative b) N max ?_
    intro i hi
    change (positive b).subst (Syn.inst i) ∈ Ω
    simpa only [b,subst_positive,subst_qsub,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero] using h i hi
  exact close max (Γ := [F]) (by simp [Uses,a]) (uniform t N x u Prf.hyp0)

#print axioms uniform_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
