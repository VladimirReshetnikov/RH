import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticSeries
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalSignedPower
import IPRADerivations.Foundations.SequenceEntries

/-! # A common integer quadratic exponent at different clearing factors -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalQuadraticExponential

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open LogarithmExponentialCoefficients (value code eval_value_code subst_value subst_code)
open FiniteExponential (power subst_power power_zero power_succ)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_nat_pair (a j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (power (pairT a zero) j) (ZT.ofNat (pw a j)) := by
  ipra_induct j using [ZT.subst_eq,subst_power,ZT.subst_ofNat,pw]
  · apply ZT.derive
    rw [ZT.toZ_eq (power_zero _), ZT.toZ_ofNat, ← natEq (pw_zero a).eqSymm]
    exact ZT.toZ_ofNat _
  · ipra_step [ih] using [ZT.subst_eq,subst_power,ZT.subst_ofNat,pw]
    ipra_scope i sh Δ shifting [a]
    apply ZT.derive
    rw [ZT.toZ_eq (power_succ _ _), ZT.toZ_mul, ZT.toZ_eq ih]
    change ZT.toZ Δ (ZT.ofNat (pw a' i)) * ZT.toZ Δ (value (pairT a' zero)) =
      ZT.toZ Δ (ZT.ofNat (pw a' (succ i)))
    rw [show ZT.toZ Δ (value (pairT a' zero)) = ZT.toZ Δ (ZT.ofNat a') from eval_value_code (ZT.ofNat a'),
      ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, natEq (pw_succ a' i), Q.mk_mul, map_mul]

theorem cancel_power_ratio (p a j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] normalize (power (pairT (a*p) zero) j) (pw p j * fact j) ≐
      normalize (ZT.ofNat (pw a j)) (fact j) := by
  have f := Common.one_le_of_pos (fact_pos (Γ := Γ) j)
  have v := Common.one_le_mul _ _ (pw_one_le hp j) f
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (normalize_well_formed _ _ v) (normalize_well_formed _ _ f)
    (normalize_preserves_value _ _ v) (normalize_preserves_value _ _ f) v f
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_eq (power_nat_pair (Γ := Γ) (a*p) j), ZT.toZ_ofNat,
    natEq (pw_mul_bases (Γ := Γ) a p j), Q.mk_mul, map_mul, _root_.mul_assoc]

theorem coefficient_ratio (p q a m A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficient p m A (pairT (a*p) zero) ≐ coefficient q m A (pairT (a*q) zero) := by
  refine RationalFiniteSum.sum_ext _ _ _ _ _ ?_
  ipra_enter [_hj] with [hp,hq] using [quo]
  ipra_scope j sh Δ shifting [p,q,a,m,A]
  have e : Δ ⊢[PRAAx] summand p' m' A' (pairT (a'*p') zero) j ≐
      summand q' m' A' (pairT (a'*q') zero) j :=
    RationalAlgebra.multiply_congr (.eqRefl _)
      ((cancel_power_ratio p' a' j hp).eqTrans (cancel_power_ratio q' a' j hq).eqSymm)
  exact RationalArgmin.rationalEq_congr
    ((body_at _ _ _ _ _).eqTrans e).eqSymm (body_at _ _ _ _ _).eqSymm (.eqRefl _)

theorem series_ratio (p q a d A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] series p d A (pairT (a*p) zero) ≐ series q d A (pairT (a*q) zero) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq] using [subst_series]
  have hm := Common.le_of_lt_succ hi
  exact (series_at _ _ _ _ _ hm).eqTrans
    ((coefficient_ratio _ _ _ _ _ hp hq).eqTrans (series_at _ _ _ _ _ hm).eqSymm)

#print axioms power_nat_pair
#print axioms cancel_power_ratio
#print axioms coefficient_ratio
#print axioms series_ratio

end LeanProofs.IPRA.Analysis.RationalQuadraticExponential
