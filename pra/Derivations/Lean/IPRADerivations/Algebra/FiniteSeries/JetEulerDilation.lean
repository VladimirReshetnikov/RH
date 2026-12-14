import IPRADerivations.Algebra.FiniteSeries.JetEuler
import IPRADerivations.Algebra.FiniteSeries.JetRescale

/-! # Second Euler differences after dilation

For E = z d/dz the coefficient of E(E(J) − J) at j is j(j−1) J_j.
The formula includes degree zero because the outer E kills that row.
After dilation by p and a constant action, any factor w satisfying
w p = j p^j can be kept as the inner scalar. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_second_at (q F N J j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j N) :
    let E := jetEuler q F N
    Γ ⊢[PRAAx] entry (E (jetAdd q F N (E J) (jetScale q F N (pred q) J))) j ≐
      coeffScale q F (j * pred j) (entry J j) := by
  have weight : Γ ⊢[PRAAx] j * (j + pred q) ≐ q * j + j * pred j := by
    ipra_cases (zero_or_succ j) as [z,pos] with [hq]
    · ipra_rw [z]
      ipra_ring
    · ipra_lc 𝔞 j * natEq pos - 𝔞 j * natEq (Common.pos_of_one_le hq)
  have vanish := ModularCoefficients.coeff_scale_dvd q F (q * j) (entry J j) hq
    (dvd_of_eq' (Common.pos_of_one_le hq) (.eqRefl _))
  refine (jet_euler_at _ _ _ _ _ hj).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((jet_add_at _ _ _ _ _ _ hj).eqTrans
    (sum_congr _ _ (jet_euler_at _ _ _ _ _ hj) (jet_scale_at _ _ _ _ _ _ hj)))).eqTrans ?_
  refine (scalar_right_congr _ _ _ (scalar_add_vec _ _ _ _ _ hq).eqSymm).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [weight] using [subst_coeffScale]
  exact (scalar_add_vec _ _ _ _ _ hq).eqTrans
    ((sum_congr _ _ vanish (.eqRefl _)).eqTrans (zero_scalar _ _ _ _ hq))

theorem jet_euler_second_dilation (q F N p H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j N) :
    let J := jetDilation q F N p H
    let E := jetEuler q F N
    Γ ⊢[PRAAx] entry (E (jetAdd q F N (E J) (jetScale q F N (pred q) J))) j ≐
      coeffScale q F (j * pred j * pw p j) (entry H j) := by
  refine (jet_euler_second_at _ _ _ _ _ hq hj).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_dilation_at _ _ _ _ _ _ hj)).eqTrans (scale_mul _ _ _ _ _ hq)

theorem jet_euler_second_act_dilation (q F R S N p C H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] lt j N) :
    let J := jetAct q F R S N C (jetDilation q F N p H)
    let E := jetEuler q F N
    Γ ⊢[PRAAx] entry (E (jetAdd q F N (E J) (jetScale q F N (pred q) J))) j ≐
      coeffScale q F (j * pred j * pw p j) (coeffMul q F R S C (entry H j)) := by
  refine (jet_euler_second_at _ _ _ _ _ hq hj).eqTrans ?_
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq)
  refine scalar_right_congr _ _ _ ((jet_act_at _ _ _ _ _ _ _ _ hj).eqTrans ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_dilation_at _ _ _ _ _ _ hj)).eqTrans
    (coeff_scalar_right _ _ _ _ _ _ _ hq hF)

theorem jet_euler_second_factored (q F R S N p C H j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hj : Γ ⊢[PRAAx] lt j N)
    (weight : Γ ⊢[PRAAx] w * p ≐ j * pw p j) :
    let J := jetAct q F R S N C (jetDilation q F N p H)
    let E := jetEuler q F N
    Γ ⊢[PRAAx] entry (E (jetAdd q F N (E J) (jetScale q F N (pred q) J))) j ≐
      coeffScale q F (p * pred j) (coeffScale q F w (coeffMul q F R S C (entry H j))) := by
  have split : Γ ⊢[PRAAx] j * pred j * pw p j ≐ p * pred j * w := by
    ipra_lc -𝔞 (pred j) * natEq weight
  refine (jet_euler_second_act_dilation _ _ _ _ _ _ _ _ _ hq hF hj).eqTrans ?_
  ipra_rw [split,scale_mul _ _ _ _ _ hq] using [subst_coeffScale]

#print axioms jet_euler_second_at
#print axioms jet_euler_second_dilation
#print axioms jet_euler_second_act_dilation
#print axioms jet_euler_second_factored

end LeanProofs.IPRA.Algebra.FiniteSeries
