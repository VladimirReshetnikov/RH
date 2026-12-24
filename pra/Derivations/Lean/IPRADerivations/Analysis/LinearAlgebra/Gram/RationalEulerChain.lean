import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantChain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEulerUpdate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfAbsorption

/-! # A lower bound for a finite product of Euler multipliers

At a fixed action we can charge the smaller exact multiplier to the
initial determinant while still using the quadratic bound on errors.
The choice may vary with the index. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalPermutationSum (boundedRange)
open RationalArgmin (rationalLE rationalEq transitive eq_le)
open RationalArithmetic (multiply)
open RationalDeterminantVariation (link chain)
open RationalDivision (rationalEq_trans)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarOne)
open RationalOrderLaws (half_le_of_add rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)

theorem quadratic_ge_one {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}
    (N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rationalLE scalarOne (fraction (pw (succ (q*q)) N) (pw (q*q) N)) := by
  refine fraction_order one one _ _ (le_refl one) (pw_one_le (Common.one_le_mul _ _ hq hq) N) ?_
  exact mul_le_mul_right _ (pw_le_pw N (by ipra_le!))

def eulerStep (D : PRAModel) (x : D.V) (S T N c a e : PTm 1) : Prop :=
  ∃ (p : PTm 2) (y q u v B P Q : PTm 1),
    boundedRange p N y ∈ theory D x ∧ le one q ∈ theory D x ∧
    le one v ∈ theory D x ∧ le u v ∈ theory D x ∧
    approximation (eulerFactor p N y (fraction u (q*v))) S T N B P Q ∈ theory D x ∧
    rationalLE (fraction (sensitivity N B * P) Q) e ∈ theory D x ∧
    rationalLE (fraction (pw (succ (q*q)) N) (pw (q*q) N)) a ∈ theory D x ∧
    (rationalEq (fraction (pw (succ (q*q)) N) (pw (q*q) N)) c ∈ theory D x ∨
      fixesAll p N y ∈ theory D x ∧
      rationalEq (fraction (pw (pred q*v + monus v u) N) (pw (q*v) N)) c ∈ theory D x)

variable {D : PRAModel} {x : D.V}

theorem eulerStep.to_link {S T N c a e : PTm 1} (h : eulerStep D x S T N c a e) :
    link D x S T N c a e := by
  obtain ⟨p,y,q,u,v,B,P,Q,range,hq,hv,hu,approx,he,ha,hc⟩ := h
  simp only [approximation,mem_and_iff] at approx
  obtain ⟨hQ,hT,hL,close⟩ := approx
  have upper := ipra_fact [range,hq,hv,hu] => fraction_bound range hq hv hu
  have unit := ipra_fact [hq,ha] => transitive (quadratic_ge_one N hq) ha
  refine ⟨eulerFactor p N y (fraction u (q*v)),B,P,Q,hQ,hT,hL,close,?_⟩
  rcases hc with hc | ⟨fixed,hc⟩
  · exact ⟨ipra_fact [hc,upper] => rationalLE_of_rationalEq_right hc upper,
      ipra_fact [hc,ha] => rationalLE_of_rationalEq_left hc ha,unit,he⟩
  · have value := ipra_fact [fixed,hq,hv,hu,hc] => rationalEq_trans (fixed_fraction fixed hq hv hu) hc
    exact ⟨ipra_fact [value] => eq_le value,
      ipra_fact [value,upper,ha] => rationalLE_of_rationalEq_left value (transitive upper ha),unit,he⟩

theorem euler_chain {S C A E : PTm 2} {N J y : PTm 1}
    (steps : ∀ i, lt i J ∈ theory D x →
      eulerStep D x (inst2 S i y) (inst2 S (succ i) y) (inst1 N y)
        (inst2 C i y) (inst2 A i y) (inst2 E i y))
    (last : rationalLE scalarOne (scalarAbs (determinant (inst2 S J y) (inst1 N y))) ∈ theory D x)
    (budget : rationalLE (multiply (product A J y) (sum E J y)) (fraction one two) ∈ theory D x) :
    rationalLE (fraction one two)
      (multiply (product C J y) (scalarAbs (determinant (inst2 S zero y) (inst1 N y)))) ∈ theory D x := by
  have total := chain (S := S) (C := C) (A := A) (E := E) (N := N) (J := J) (y := y)
    (D := D) (x := x) fun i hi => (steps i hi).to_link
  exact ipra_fact [last,total,budget] => half_le_of_add (transitive last total) budget

#print axioms quadratic_ge_one
#print axioms eulerStep.to_link
#print axioms euler_chain

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
