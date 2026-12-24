import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelVanishing

/-! # Reflection of a Newton kernel column

The row indexed by the inverse of v singles out the two entries at v
and N−v. Evaluating the two indicators separately also works for N = 2,
where they select the same entry. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open ModularArithmetic (inverseResidue subst_inverseResidue)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply)
open RationalIndicatorWeight (body body_at sum_indicator)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalKernelColumn (column column_guard)
open RationalNormalForm (wellFormed)
open RationalSumAdditivity (addedBody added_term sum_additive)
open NewtonWeightedKernel (data subst_data kernel summand summand_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N v e X K j : PTm n}

theorem inverse_row_sum (f : PTm 2) (e x : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (wf : Γ ⊢[PRAAx] wellFormed (inst2 f v x))
    (wr : Γ ⊢[PRAAx] wellFormed (inst2 f (monus N v) x)) :
    Γ ⊢[PRAAx] add (rowSum f N e (inverseResidue v N) x)
      (multiply (integerCode (sign (succ e))) (inst2 f v x)) ≐
      add (kernel f N e (inverseResidue v N) x) (inst2 f (monus N v) x) := by
  have hr := (UnitReflection.reflected hn hv uv).andE₁
  let a := pairT (inverseResidue v N) (data N e x)
  let b := pairT (monus N v) x
  refine (add_congr (.eqRefl _) (multiply_congr (.eqRefl _)
    (sum_indicator f N v x hv wf).eqSymm)).eqTrans
    ((RationalSumLinearity.sum_add_mul_eq (corrected f) (body f)
      (addedBody (summand f) (body f)) N a _ (pairT a b) _ ?_).eqTrans
      ((sum_additive _ _ N a b).eqTrans
        (add_congr (.eqRefl _) (sum_indicator f N _ x hr wr))))
  unfold a b
  ipra_enter [hi] with [hn,hv,uv] using [subst_pairT,subst_data,subst_inverseResidue,
    subst_sign,subst_integerCode,↓Gcd.subst_gcd]
  exact ipra_chain [
    add_congr (corrected_at f _ _ _ _ _) (multiply_congr (.eqRefl _) (body_at f _ _ _)),
    weighted_inverse_split _ _ hn hv uv hi,
    ← add_congr (summand_at f _ _ _ _ _) (body_at f _ _ _),
    ← added_term (summand f) (body f) _ _ _]

theorem column_parity (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K)
    (hn : Γ ⊢[PRAAx] le two N) (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] inst2 column (monus N v) (pairT X j) ≐
      multiply (integerCode (sign (succ e))) (inst2 column v (pairT X j)) := by
  have u := UnitReflection.inverse_row hn uv
  exact RationalLinearCancellation.eq_mul_of_sum_eq_sum
    (inverse_row_sum column e _ hn hv uv (column_guard X j v) (column_guard _ _ _))
    (row_zero h hj u.andE₁ u.andE₂.andE₁)
    (unit_vanish h hj hn u.andE₁ u.andE₂.andE₁) (column_guard _ _ _)

#print axioms inverse_row_sum
#print axioms column_parity

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
