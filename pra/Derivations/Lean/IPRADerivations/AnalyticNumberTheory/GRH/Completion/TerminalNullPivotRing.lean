import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotColumn

/-! Reading the integral coefficients of the Gaussian polynomial compiler modulo q respects addition and multiplication. Use equality up to multiples of q, so the two input representations need not be normalized alike. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalSyntheticCoefficientValues
  (qadd_recode_left qadd_recode_right qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_zero signed_one)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral integer_parts_of_reading)
open SourceCoefficientReductionIntegralCoefficients (integral_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_modulus (q x y u v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] x+q*u ≐ y+q*v) :
    Γ ⊢[PRAAx] rem x q ≐ rem y q := by
  have pos := Common.pos_of_one_le hq
  exact (Division.div_mod_add_mul (x := x) (k := u) pos).andE₂.eqSymm.eqTrans
    ((congrAp2 remF h (.eqRefl _)).eqTrans (Division.div_mod_add_mul pos).andE₂)

theorem lift_reading (q z a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] recode z ≐ signed a b) :
    Γ ⊢[PRAAx] rem (integerLift q z) q ≐ rem (a+monus q one*b) q := by
  have parts := integer_parts_of_reading z a b h
  apply same_modulus q _ _ b (integerNeg z) hq
  unfold integerLift
  ipra_lc natEq parts.andE₁ - natEq parts.andE₂ + natEq (monus_max (Γ := Γ) a b) +
    𝔞 b*natEq (eq_add_of_le hq) - 𝔞 (integerNeg z)*natEq (eq_add_of_le hq)

theorem lift_add (q a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] rem (integerLift q (qadd a b)) q ≐ rem (integerLift q a+integerLift q b) q := by
  have read := (recode_eq _ (qadd_canonical (Γ := Γ) a b)).eqTrans
    ((qadd_recode_left a b).eqSymm.eqTrans ((qadd_recode_right _ b).eqSymm.eqTrans
      ((qadd_congr ha hb).eqTrans (signed_add _ _ _ _))))
  refine (lift_reading q _ _ _ hq read).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  unfold integerLift
  ipra_ring

theorem lift_mul (q a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] rem (integerLift q (qmul a b)) q ≐ rem (integerLift q a*integerLift q b) q := by
  have read := (recode_eq _ (qmul_canonical (Γ := Γ) a b)).eqTrans
    ((qmul_recode_left a b).eqSymm.eqTrans ((qmul_recode_right _ b).eqSymm.eqTrans
      ((qmul_congr ha hb).eqTrans (signed_mul _ _ _ _))))
  refine (lift_reading q _ _ _ hq read).eqTrans ?_
  apply same_modulus q _ _ (monus q one*integerNeg a*integerNeg b) (integerNeg a*integerNeg b) hq
  unfold integerLift
  ipra_lc 𝔞 (monus q one*integerNeg a*integerNeg b)*natEq (eq_add_of_le hq) -
    𝔞 (integerNeg a*integerNeg b)*natEq (eq_add_of_le hq)

#print axioms same_modulus
#print axioms lift_reading
#print axioms lift_add
#print axioms lift_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
