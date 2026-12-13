import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMeanInstances

/-! Recover the bounded correlation test in any maximal consistent set from the separate inequalities at nonidentity term indices. The profile can vary with the term. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalArgmin (left)
open RationalGaussianEmbedding (scalarZero)
open RationalSupMetric (numeratorOf)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianPositiveRealArithmetic (positive subst_positive)
open SpreadPositiveType (weight subst_weight)
open TerminalContext (Consistent Uses close decide_formula all_of_instances)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def excess (S : PTm 3) (f : PTm 2) (M d y x T b v g : PTm n) :=
  qsub (naturalPoint (inst2 f g x*unitCost d b)) (qmul (naturalPoint (T*v)) (weight S M d g y))
ipra_subst excess [subst_weight,subst_unitCost]

private def test (g e : PTm n) : BFm n :=
  .imp (.not (.eq zero g)) (.and (.eq (left (sndT e) scalarZero) (left scalarZero (sndT e)))
    (.le (numeratorOf (fstT e)).neg (numeratorOf (fstT e)).pos))

theorem off_mem (S : PTm 3) (f : PTm 2) (G M d y x T b v : PTm n)
    (max : Maximal Consistent Ω)
    (h : ∀ g : PTm n, lt g G ∈ Ω → neg (zero ≐ g) ∈ Ω → positive (excess S f M d y x T b v g) ∈ Ω) :
    off S f G M d y x T b v ∈ Ω := by
  let e := excess S f (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift x) (Syn.shift T)
    (Syn.shift b) (Syn.shift v) (var 0)
  refine all_of_instances (test (var 0) e) G max ?_
  intro g hg
  change (neg (zero ≐ var 0) ⟶ positive e).subst (Syn.inst g) ∈ Ω
  simp only [e,Fm.subst_imp,subst_neg,Fm.subst_eq,PTm.subst_zero,subst_positive,subst_excess,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  rcases decide_formula max (neg (zero ≐ g)) with yes | no
  · exact close max (Γ := [positive (excess S f M d y x T b v g)]) (by simp [Uses,h g hg yes])
      (.impI Prf.hyp1)
  · exact close max (Γ := [neg (zero ≐ g) ⟶ Fm.bot]) (by simp [Uses,no])
      (.impI (.botE _ (Prf.hyp1.impE Prf.hyp0)))

#print axioms off_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
