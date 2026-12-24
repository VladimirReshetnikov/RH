import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFractionSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoSidedGap
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Summing a two-sided estimate with a common divisor

If two lists differ term by term by at most h(i)/D and the sum of h
is at most U, the two sums differ by at most U/D. The length need
not be standard. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalTwoSidedGap (gap enlarge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def charge (h : PTm 2) (D : PTm 1) : PTm 2 :=
  multiply (fraction one (inst1 D (var 1))) h

private theorem charge_at (h : PTm 2) (D : PTm 1) (i y : PTm n) :
    inst2 (charge h D) i y = multiply (fraction one (inst1 D y)) (inst2 h i y) := by
  simp only [charge,inst2,subst_multiply,subst_fraction,one,PTm.subst_succ,PTm.subst_zero,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem charge_sum {h : PTm 2} {D : PTm 1} {N U y : PTm n}
    (hd : Γ ⊢[PRAAx] le one (inst1 D y))
    (mass : Γ ⊢[PRAAx] rationalLE (sum h N y) (fraction U one)) :
    Γ ⊢[PRAAx] rationalLE (sum (charge h D) N y) (fraction U (inst1 D y)) := by
  refine rationalLE_congr (.eqRefl _) (RationalNonnegativePowers.fraction_congr
    (one_mul U) (.eqRefl _)) (sum_le_fraction _ _ _ _ _ _ _ _ hd ?_ mass)
  ipra_enter [_hi] using [subst_inst1]
  rw [charge_at]
  exact reflexive _

variable {M : PRAModel} {x : M.V} {f g h : PTm 2} {N U y : PTm 1}

theorem upperGap_of_rows
    (rows : ∀ i, lt i N ∈ theory M x → rationalLE (inst2 f i y)
      (add (inst2 g i y) (inst2 h i y)) ∈ theory M x) :
    upperGap f g h N y ∈ theory M x := by
  unfold upperGap
  rw [bounded_iff M x]
  swap
  · exact trivial
  simpa only [subst_rationalLE,subst_inst2,subst_add,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using rows

theorem scaled_gap {D : PTm 1} (hd : le one (inst1 D y) ∈ theory M x)
    (mass : rationalLE (sum h N y) (fraction U one) ∈ theory M x)
    (rows : ∀ i, lt i N ∈ theory M x → gap (inst2 f i y) (inst2 g i y)
      (multiply (fraction one (inst1 D y)) (inst2 h i y)) ∈ theory M x) :
    gap (sum f N y) (sum g N y) (fraction U (inst1 D y)) ∈ theory M x := by
  have step (i) (hi : lt i N ∈ theory M x) :
      gap (inst2 f i y) (inst2 g i y) (inst2 (charge h D) i y) ∈ theory M x := by
    rw [charge_at]
    exact rows i hi
  have ab := upperGap_of_rows fun i hi => (mem_and_iff.mp (step i hi)).1
  have ba := upperGap_of_rows fun i hi => (mem_and_iff.mp (step i hi)).2
  ipra_derive [hd,mass,ab,ba]
  exact enlarge (.andI (sum_gap ab) (sum_gap ba)) (charge_sum hd mass)

#print axioms upperGap_of_rows
#print axioms scaled_gap

end LeanProofs.IPRA.Analysis.RationalFiniteSum
