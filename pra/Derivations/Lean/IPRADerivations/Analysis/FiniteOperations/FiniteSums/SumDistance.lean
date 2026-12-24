import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignVariation

/-! # A uniform termwise bound for the distance between two sums

The two programs can have different parameters. Specialize both
to the current point before summing the absolute differences. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open NaturalDistance

open RowVariation (pull inst2_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_pull (f : PTm 2) (z : PTm 1) (N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (pull f z)) N y ≐ ap2 (sumF f) N (inst1 z y) := by
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  rw [inst2_pull]
  unfold Syn.shift
  rw [subst_inst1]
  exact .eqRefl _

theorem sum_distance {M : PRAModel} {x : M.V} (F G : PTm 2) (N y z : PTm 1) {K : PTm 1}
    (pointwise : ∀ i, lt i N ∈ theory M x →
      le (absd (inst2 F i y) (inst2 G i z)) K ∈ theory M x) :
    le (absd (ap2 (sumF F) N y) (ap2 (sumF G) N z)) (N*K) ∈ theory M x := by
  let e := adB (pull F y) (pull G z)
  have all := bounded M x (le (inst2 e (var 0) (Syn.shift (var 0 : PTm 1)))
    (Syn.shift K)) trivial N (by
      intro i hi
      simp only [subst_le,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      simp only [e,inst2_adB,inst2_pull,inst1_var]
      exact pointwise i hi)
  ipra_derive [all]
  refine le_congr (absd_congr ?_ ?_) (.eqRefl _) (le_trans
    (absd_sum (pull F y) (pull G z) N (var 0)) (sum_le_uniform_bound e all))
  · simpa only [inst1_var] using sum_pull F y N (var 0)
  · simpa only [inst1_var] using sum_pull G z N (var 0)

#print axioms sum_pull
#print axioms sum_distance

end LeanProofs.IPRA.Analysis.CoordinateLines
