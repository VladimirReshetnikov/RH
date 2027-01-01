import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianCofactorSigns

/-! # Products of powers with cofactor signs

Accumulate the sign exponents and the degrees independently. The base
is arbitrary, including zero, and either sum can be empty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLaplace

open_ipra
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (power_add qmul_shuffle)
open GaussianRationalReciprocal (power powerF power_zero subst_power)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_of_signed_powers (A B C : PTm 2) (N x y w z : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐ qmul (unitSign (inst2 B (var 0) (Syn.shift y)))
        (power (Syn.shift z) (inst2 C (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] qprod A N x ≐ qmul (unitSign (ap2 (sumF B) N y)) (power z (ap2 (sumF C) N w)) := by
  ipra_induct_upto N using [subst_qprod,subst_qmul,subst_power,subst_unitSign]
  · have s := (unit_sign_congr (sum_zero (Γ := Γ) B y)).eqTrans (sign_bit_even _ par_zero)
    have p := (congrAp2 powerF (sum_zero (Γ := Γ) C w) (.eqRefl z)).eqTrans (power_zero z)
    exact ipra_chain [product_zero _ _,← qmul_one_right _ qone_canonical,← qmul_congr s p]
  · ipra_step [ih,hi] using [subst_qprod,subst_qmul,subst_power,subst_unitSign]
    exact ipra_chain [product_succ _ _ _,qmul_congr ih (h.allOpen.wk2.impE hi),qmul_shuffle _ _ _ _,
      ← qmul_congr (unit_sign_add _ _) (power_add _ _ _),
      ← qmul_congr (unit_sign_congr (sum_succ' _ _ _)) (congrAp2 powerF (sum_succ' _ _ _) (.eqRefl _))]

#print axioms product_of_signed_powers

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLaplace
