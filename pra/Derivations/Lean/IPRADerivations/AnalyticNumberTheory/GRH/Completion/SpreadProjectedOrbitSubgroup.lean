import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitCovariance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextSearch

/-! A bounded search for a violating address turns the individual subgroup tests into a single universally quantified covariance law in a maximal theory. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalRightMapRank (rightMap)
open SpreadTranslatedTable (translate)
open SpreadMatrixCompression (rowGram)
open TerminalContext (Consistent all_of_instances)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

private def rectangle (A B M N : PTm n) : BFm n :=
  .all M (.all (Syn.shift N) (.eq
    (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0))
    (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0)) (var 0))))

private def unit (A d : PTm n) : BFm n :=
  .all d (.all (Syn.shift d) (.eq
    (recode (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0)))
    (delta (Syn.shift (var 0)) (var 0))))

private def covarianceTest (S : PTm 3) (index V : PTm 2) (M d y z g : PTm n) : BFm n :=
  let X := translate S M d (inst2 index g y) y
  let Y := translate S M d zero y
  let W := inst2 V g z
  .and (unit (rowGram W d d) d) (rectangle X (rightMap Y W M d d) M d)

theorem subgroup_of_instances (S : PTm 3) (index V : PTm 2) (M J d y z : PTm n)
    (max : Maximal Consistent Ω)
    (h : ∀ g : PTm n, lt g J ∈ Ω → covariance S index V M d y z g ∈ Ω) :
    subgroup S index V M J d y z ∈ Ω := by
  refine all_of_instances (covarianceTest S index V (Syn.shift M) (Syn.shift d)
    (Syn.shift y) (Syn.shift z) (var 0)) J max ?_
  intro g hg
  change (covariance S index V (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift z)
    (var 0)).subst (Syn.inst g) ∈ Ω
  simpa only [subst_covariance,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h g hg

#print axioms subgroup_of_instances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
