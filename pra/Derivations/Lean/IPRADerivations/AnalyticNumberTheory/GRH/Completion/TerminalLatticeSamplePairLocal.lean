import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDictionary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairContext

/-! The conjugate addresses may be chosen independently in a
maximal consistent family. The internal search records them in
one list without requiring a uniform choice by the caller. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded boundedSyntax qsub)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalContext (Uses Consistent close all_of_instances)
open TerminalGeneratorProjection (approx)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
include max

theorem pool_of_partners (W m i E B R : PTm n)
    (p : ∀ j : PTm n, lt j (succ (fstT W)) ∈ Ω →
      ∃ k : PTm n, lt k (succ (fstT W)) ∈ Ω ∧
        approx (point (evaluation W m i k)) (evaluation W m i j) E B R ∈ Ω) :
    pairedPool W (companions W m i E R) m i E B R ∈ Ω := by
  let D := companions W m i E R
  let v := fun j => evaluation (Syn.shift W) (Syn.shift m) (Syn.shift i) j
  let j : PTm (n+1) := var 0
  let k := get (redirect (Syn.shift W) (Syn.shift D)) j
  let A : BFm (n+1) := .and
    (boundedSyntax (qsub (point (v k)) (v j)) (Syn.shift E) (Syn.shift R))
    (boundedSyntax (v j) (Syn.shift B) one)
  have all : formula (.all (succ (fstT W)) A) ∈ Ω := by
    refine all_of_instances _ _ max ?_
    intro t ht
    obtain ⟨u,hu,ok⟩ := p t ht
    change (pairedSample (Syn.shift W) (Syn.shift D) (Syn.shift m) (Syn.shift i)
      (Syn.shift E) (Syn.shift B) (Syn.shift R) j).subst (Syn.inst t) ∈ Ω
    simp only [j,subst_pairedSample,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact close max (Γ := [lt t (succ (fstT W)), lt u (succ (fstT W)),
      approx (point (evaluation W m i u)) (evaluation W m i t) E B R])
      (by simp [Uses,ht,hu,ok]) (paired_of_companion W m i E R t B u Prf.hyp0 Prf.hyp1 Prf.hyp2)
  rw [formula] at all
  simp only [Syn.shift,PTm.subst_succ,subst_fstT] at all
  exact all

#print axioms pool_of_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
