import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalTupleExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNaturalSum
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics

/-! # Summing one binary character factor

For column j, choice zero contributes one and choice one contributes
the sign in position (i,j). The two contributions add to zero or two.
No symmetry or independence of the columns is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianRationalFubini (row row_zero row_succ rowSumBody row_sum_at)
open GaussianRationalHorner (qzero canonical)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_one natural_point_add subst_naturalPoint)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (power power_zero powerF subst_power)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qzero_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binary (a : PTm n) := a ≐ qone ⋎ a ≐ qnegative qone
ipra_subst binary

def factor (S : PTm 3) : PTm 3 :=
  power (inst3 S (var 0) (fstT (var 2)) (sndT (var 2))) (var 1)

def pairSum (S : PTm 3) (i j x : PTm n) :=
  inst2 (rowSumBody (factor S)) i (pairT two (pairT j x))

ipra_subst pairSum

theorem factor_at (S : PTm 3) (i j x b : PTm n) :
    Γ ⊢[PRAAx] inst3 (factor S) i b (pairT j x) ≐ power (inst3 S i j x) b := by
  ipra_eval! [factor,subst_power,subst_inst3]

theorem pair_sum (S : PTm 3) (i j x a : PTm n) (h : Γ ⊢[PRAAx] inst3 S i j x ≐ a)
    (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] pairSum S i j x ≐ GaussianRationalHorner.qadd qone a := by
  have first := (row_succ (Γ := Γ) (factor S) i zero (pairT j x)).eqTrans
    ((qadd_congr (row_zero _ _ _) ((factor_at S i j x zero).eqTrans (power_zero _))).eqTrans
      (qzero_add _ qone_canonical))
  have last := (factor_at (Γ := Γ) S i j x one).eqTrans
    ((congrAp2 powerF (.eqRefl _) h).eqTrans (power_one a ha))
  exact (row_sum_at _ _ _ _).eqTrans ((row_succ _ _ one _).eqTrans (qadd_congr first last))

theorem pair_cancel (S : PTm 3) (i j x : PTm n)
    (h : Γ ⊢[PRAAx] inst3 S i j x ≐ qnegative qone) :
    Γ ⊢[PRAAx] pairSum S i j x ≐ qzero :=
  (pair_sum S i j x _ h (qnegative_canonical _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)

theorem pair_binary (S : PTm 3) (i j x : PTm n)
    (h : Γ ⊢[PRAAx] binary (inst3 S i j x)) :
    Γ ⊢[PRAAx] pairSum S i j x ≐ qzero ⋎ pairSum S i j x ≐ naturalPoint two := by
  unfold binary at h
  ipra_cases h as [pos,neg]
  · refine .orI₂ ((pair_sum S i j x _ pos qone_canonical).eqTrans ?_)
    refine (qadd_congr natural_point_one.eqSymm natural_point_one.eqSymm).eqTrans
      ((natural_point_add one one).eqTrans ?_)
    exact GaussianRationalNaturalSum.point_congr (by ipra_ring)
  · exact .orI₁ (pair_cancel S i j x neg)

#print axioms factor_at
#print axioms pair_sum
#print axioms pair_cancel
#print axioms pair_binary

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
