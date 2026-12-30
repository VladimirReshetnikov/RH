import IPRADerivations.Analysis.Exponential.Polynomials.GaussianPositiveExponent
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorFamilyDimensions
import IPRADerivations.Foundations.DivisionBounds
import IPRADerivations.Core.PredecessorBounds

/-! # Positive powers across a rectangular block

Use the address B*a+b for row a and column b. The common width for
weights 1+a+b is 1+pred A+pred B, even if a dimension vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open GaussianMinorProjection (count count_at)
open GaussianMonomialSum (within positiveBody)
open GaussianExponentialPolynomialSum (exponent coefficientsAt positive_exponent)
open GaussianRationalHorner (evaluate)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPolynomialBuffers (higher)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def area (A B : PTm 1) := count (B*A)

def bound (A B : PTm 1) := pred A + pred B

def weight (B : PTm 1) : PTm 2 :=
  let b := inst1 (count B) (var 1)
  quo (var 0) b + rem (var 0) b

theorem area_at (A B : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (area A B) (pairT j (pairT i x)) ≐ inst1 B x * inst1 A x := by
  have e := count_at (Γ := Γ) (B*A) j i x
  simpa only [area,inst1,PTm.subst_mul,GaussianMinorProjection.datum] using e

theorem weight_at (B : PTm 1) (j i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (weight B) t (pairT j (pairT i x)) ≐
      quo t (inst1 B x) + rem t (inst1 B x) := by
  simp only [inst2,weight,PTm.subst_add,quo,rem,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have e := count_at (Γ := Γ) B j i x
  exact congrAdd (congrAp2 quoF (.eqRefl t) e) (congrAp2 remF (.eqRefl t) e)

theorem weight_bound (A B : PTm 1) (j i x : PTm n) :
    Γ ⊢[PRAAx] within (weight B) (inst1 (bound A B) x) (inst1 (area A B) (pairT j (pairT i x)))
      (pairT j (pairT i x)) := by
  unfold within
  ipra_enter [ht]
  ipra_scope t sh Δ shifting [j,i,x]
  have r := rectangle_bounds _ _ _ (lt_congr (.eqRefl t)
    ((area_at A B j' i' x').eqTrans (mul_comm _ _)) ht)
  have b : inst1 (bound A B) x' = pred (inst1 A x') + pred (inst1 B x') := by simp [inst1,bound]
  have cap : Δ ⊢[PRAAx] le (inst2 (weight B) t (pairT j' (pairT i' x'))) (inst1 (bound A B) x') := by
    rw [b]
    exact le_congr (weight_at B j' i' x' t).eqSymm (.eqRefl _)
      (Common.add_le_add (Common.le_pred_of_lt r.andE₁) (Common.le_pred_of_lt r.andE₂))
  exact cap

def generator (f : PTm 2) (A B : PTm 1) :=
  higher (coefficientsAt f (weight B) (bound A B) (area A B))

theorem rectangle_exponent (f : PTm 2) (A B : PTm 1) (j i x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (exponent (generator f A B) (succ (inst1 (bound A B) x)) j i x) z ≐
      sum (positiveBody f (weight B)) (inst1 B x * inst1 A x) (pairT (pairT j (pairT i x)) z) :=
  (positive_exponent f z (weight_bound A B j i x)).eqTrans
    (GaussianRationalFiniteSum.sum_index_congr _ (area_at A B j i x) (.eqRefl _))

#print axioms area_at
#print axioms weight_at
#print axioms weight_bound
#print axioms rectangle_exponent

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
