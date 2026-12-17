import IPRADerivations.Algebra.DividedPowers.TableMap
import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.DividedPowers.TableChainRule
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits

/-! # Change of coefficients for table powers, table evaluations and polynomial derivatives

A coefficient homomorphism `f`, applied to every entry of a divided-power
table, commutes with the product of tables (`jet_map_table_mul`). Hence it
commutes with

* powers: `jet_map_table_power`;
* Taylor sums `Σ_{k<m} A_k Z^k` and evaluations `A(Z)`:
  `jet_map_table_taylor`, `jet_map_eval_table`, where `f` is applied to the
  coefficient list `A` as well;
* the derivative of a coefficient list, `polyDerivative`, whose entries are
  `(i+1)·A_{i+1}`: `jet_map_poly_derivative`. A homomorphism commutes with
  scaling by a number between any two moduli (`coeff_map_scale_of_hom`).

The source and target packets and their moduli are arbitrary. These are the
table counterparts of `FiniteSeries.jet_map_power` and
`FiniteSeries.jet_map_eval`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_table_power (f : PTm 2) (Q D R S q J r s x N Z m : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (tablePower Q D R S N Z m) ≐
      tablePower q J r s N (jetMap f N x Z) m := by
  ipra_induct m using [subst_jetMap,subst_tablePower]
  · refine (jet_map_congr f _ _ (table_power_zero _ _ _ _ _ _)).eqTrans (Prf.eqTrans ?_
      (table_power_zero _ _ _ _ _ _).eqSymm)
    exact jet_map_unit _ _ _ _ _ _ _ _ _ _ _ hom
  · ipra_step [ih] with [hQ,hq,hom] using [subst_coeffHom,subst_jetMap,subst_tablePower]
    refine (jet_map_congr f _ _ (table_power_succ _ _ _ _ _ _ _)).eqTrans (Prf.eqTrans ?_
      (table_power_succ _ _ _ _ _ _ _).eqSymm)
    exact (jet_map_table_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqTrans
      (table_mul_congr _ _ _ _ _ ih (.eqRefl _))

/-- The map commutes with a Taylor sum of `m` terms; the coefficient list is mapped at any length
`M ≥ m`. -/
theorem jet_map_table_taylor (f : PTm 2) (Q D R S q J r s x N m M Z A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) (hm : Γ ⊢[PRAAx] le m M) :
    Γ ⊢[PRAAx] jetMap f N x (tableTaylor Q D R S N m Z A) ≐
      tableTaylor q J r s N m (jetMap f N x Z) (jetMap f M x A) := by
  refine jet_map_sum f tableTaylorBody tableTaylorBody Q D R S q J r s x N m _ _ hom ?_
  ipra_enter [hi] with [hQ,hq,hom,hm] using [subst_coeffHom,subst_jetMap,subst_taylorData]
  refine (jet_map_congr f _ _ (table_taylor_body _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (table_taylor_body _ _ _ _ _ _ _ _).eqSymm
  exact jet_act_congr _ _ _ _ _ (jet_map_at f _ _ _ _ (lt_of_lt_of_le hi hm)).eqSymm
    (jet_map_table_power f _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom)

/-- The map commutes with the evaluation of a coefficient list at a table. -/
theorem jet_map_eval_table (f : PTm 2) (Q D R S q J r s x d N Z A : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f N x (evalTable Q D R S d N Z A) ≐
      evalTable q J r s d N (jetMap f N x Z) (jetMap f (succ d) x A) :=
  jet_map_table_taylor f Q D R S q J r s x N (succ d) (succ d) Z A hQ hq hom (le_refl _)

/-- The map commutes with the derivative of a coefficient list, between any two moduli. -/
theorem jet_map_poly_derivative [UnitalCoefficients] (f : PTm 2) (Q D R S q J r s x M A : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f M x (polyDerivative Q D M A) ≐
      polyDerivative q J M (jetMap f (succ M) x A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hQ,hD,hR,hq,hJ,hr,hom] using
    [subst_coeffHom,subst_jetMap,subst_polyDerivative,pw]
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (poly_derivative_at _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (poly_derivative_at _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (coeff_map_scale_of_hom f _ _ _ _ _ _ _ _ _ _ _ hQ hD hR hq hJ hr hom).eqTrans ?_
  exact scalar_right_congr _ _ _ (jet_map_at f _ _ _ _ (Common.succ_le_succ hi)).eqSymm

#print axioms jet_map_table_power
#print axioms jet_map_table_taylor
#print axioms jet_map_eval_table
#print axioms jet_map_poly_derivative

end LeanProofs.IPRA.Algebra.DividedPowers
