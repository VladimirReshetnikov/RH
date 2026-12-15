import IPRADerivations.Algebra.DividedPowers.OrdinaryFinite
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # Reading the leading term of a reduced ordinary jet

The correction may have an arbitrary multiplier in the quotient
ring. Only the order of its last factor matters. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ)

omit [ModularCoefficients] in
theorem leading_of_remainder (A B E k : PTm n)
    (fixed : Γ ⊢[PRAAx] reduceTable c A ≐ A)
    (unit : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) B ≐ B)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F c.N E (succ k))
    (eq : ofJet c A = ofJet c (jetMonomial c.q c.F c.N k B) + ofJet c E) :
    Γ ⊢[PRAAx] jetVanish c.q c.F c.N A k ⋏ (lt k c.N ⟶ entry A k ≐ B) := by
  let M := jetMonomial c.q c.F c.N k B
  have pos := table_modulus_pos c
  have mon : Γ ⊢[PRAAx] reduceTable c M ≐ M :=
    (jet_act_monomial _ _ _ _ _ _ _ _ pos).eqTrans
      (jet_monomial_congr _ _ _ (.eqRefl _) unit)
  have h := fixed.eqSymm.eqTrans (((of_jet_eq c).mp eq).eqTrans
    ((reduce_table_add c M E).eqTrans
      (jet_add_congr _ _ _ mon (.eqRefl _))))
  have tail := jet_vanish_act _ _ c.R c.S _ (coeffUnit c.q c.F c.R c.S) _ _ low
  ipra_rw [h] using [subst_jetVanish,subst_entry]
  refine .andI (jet_vanish_add _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _)
    (jet_vanish_weaken _ _ _ _ _ _ tail (le_of_lt (le_refl _)))) (.impI ?_)
  have live : lt k c.N :: Γ ⊢[PRAAx] lt k c.N := .hyp0
  refine (jet_add_at _ _ _ _ _ _ live).eqTrans ?_
  refine (sum_congr _ _ (jet_monomial_hit _ _ _ _ _ _ live (.eqRefl _))
    (jet_vanish_at _ _ _ _ _ _ tail.wk live (le_refl _))).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) unit.wk.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos.wk).eqTrans unit.wk)

theorem leading_of_power_error (A B X : PTm n) {ν : ℕ} (pos : 0 < ν)
    (fixed : Γ ⊢[PRAAx] reduceTable c A ≐ A)
    (unit : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) B ≐ B)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F c.N X two)
    (eq : ∃ w : Jet c, ofJet c A = constant c B *
      ofJet c (indeterminateJet c.q c.F c.R c.S c.N)^ν + w * ofJet c X ^ ν) :
    Γ ⊢[PRAAx] jetVanish c.q c.F c.N A (num ν) ⋏
      (lt (num ν) c.N ⟶ entry A (num ν) ≐ B) := by
  obtain ⟨w, hw⟩ := eq
  induction w using jet_ind c with
  | h W =>
    have hk : Γ ⊢[PRAAx] le one (num ν) := Foundations.NumeralPrimes.num_le (a := 1) pos
    have gap : Γ ⊢[PRAAx] le (succ (num ν)) (two*num ν) := by
      refine le_congr (succ_eq_add_one _).eqSymm ?_ (add_le_add₂ (le_refl _) hk)
      ipra_ring
    let Y := indeterminateJet c.q c.F c.R c.S c.N
    let E := jetMul c.q c.F c.R c.S c.N W (jetPower c.q c.F c.R c.S c.N X (num ν))
    refine leading_of_remainder c A B E _ fixed unit ?_ ?_
    · exact jet_vanish_weaken _ _ _ _ _ _ (jet_vanish_mul _ _ _ _ _ _ _ _ _
        (jet_vanish_trivial _ _ _ _) (jet_vanish_power _ _ _ _ _ _ _ _ low))
        (le_trans gap (le_add_left _ _))
    have u := (coeff_mul_comm c.q c.F c.R c.S B _ (table_modulus_pos c) c.hF).eqTrans unit
    rw [hw, ← of_jet_power_num c Y, ← of_jet_power_num c X, ← of_jet_act]
    exact congrArg (· + ofJet c E) (of_jet_congr c
      ((jet_act_congr _ _ _ _ _ (.eqRefl _) (indeterminate_power _ _ _ _ _ _ c.hq c.hF c.hR)).eqTrans
        ((jet_act_monomial _ _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans
          (jet_monomial_congr _ _ _ (.eqRefl _) u))))

#print axioms leading_of_remainder
#print axioms leading_of_power_error

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
