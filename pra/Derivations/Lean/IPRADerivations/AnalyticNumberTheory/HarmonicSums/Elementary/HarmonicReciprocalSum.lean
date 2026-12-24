import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableLabel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleValue
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicReciprocalDeletion

/-! # The sum of ordinary reciprocals still present at a given stage

Use the single label zero for all rows. When only the unit remains,
the scalar sum is one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (ordinary ordinary_at)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarOne)
open RationalNonnegativePowers (fraction_congr)
open RationalSumSingle (single_value)
open RationalSumTable (data subst_data labelTest label_test masked terms sum_bind)

def survivors (u stop : PTm 2) (N : PTm 1) : PTm 2 :=
  sum (masked (labelTest stop zero) (ordinary u)) (inst1 N (var 1)) (data zero zero (var 0) (var 1))

variable {M : PRAModel} {x : M.V}

theorem survivors_list (u stop : PTm 2) (N t : PTm 1) :
    reciprocalList M x u stop (terms (masked (labelTest stop zero) (ordinary u)) t zero zero)
      N t (inst2 (survivors u stop N) t (var 0)) := by
  constructor
  · simp only [survivors,inst2,subst_sum,subst_inst1,subst_data,PTm.subst_zero,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
    ipra_derive []
    exact rationalEq_of_eq (sum_bind _ _ _)
  · intro l _
    have always : (inst3 zero l zero (var 0) ≐ zero) ∈ theory M x := by
      simp only [inst3,PTm.subst_zero]
      ipra_derive []
      exact .eqRefl _
    have h := label_test M x stop zero t zero zero l
    rw [and_iff_left always] at h
    rw [← ordinary_at]
    exact h.pick_term (ordinary u)

theorem reciprocalList.last {u stop F : PTm 2} {N t s k : PTm 1}
    (list : reciprocalList M x u stop F N t s) (hk : lt k N ∈ theory M x)
    (unit : (inst2 u k (var 0) ≐ one) ∈ theory M x)
    (last : ∀ l, lt l N ∈ theory M x →
      (lt t (inst2 stop l (var 0)) ∈ theory M x ↔ (l ≐ k) ∈ theory M x)) :
    rationalEq s scalarOne ∈ theory M x := by
  have term := single_value (F := F) (y := var 0) hk fun l hl ne =>
    (list.2 l hl).2 fun live => ne ((last l hl).mp live)
  have same : (k ≐ k) ∈ theory M x := by ipra_derive []; exact .eqRefl _
  ipra_derive [read := list.1,term,value := (list.2 k hk).1 ((last k hk).mpr same),unit]
  exact rationalEq_trans (rationalEq_trans read term)
    (rationalEq_trans value (rationalEq_of_eq (fraction_congr (.eqRefl _) unit)))

#print axioms survivors_list
#print axioms reciprocalList.last

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSieve
