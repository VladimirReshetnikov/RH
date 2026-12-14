import IPRADerivations.Algebra.DividedPowers.OrdinaryDilation
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse
import IPRADerivations.Algebra.FiniteSeries.CongruencePowers

/-! # Table identities for the inverse of a principal unit

The inverse has constant term one and preserves support on multiples
of a given modulus. The product with its input is the actual unit
table, even when the input code has not been reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem inverse_unit_initial (B : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S) :
    Γ ⊢[PRAAx] entry (inverseUnit c.q c.F c.R c.S c.N B) zero ≐ coeffUnit c.q c.F c.R c.S := by
  refine (entry_congr (jet_power_reduced_input c B _) (.eqRefl _)).eqTrans ?_
  refine (jet_power_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) hn).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ hb (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ c.hq c.hF c.hR)

theorem inverse_unit_support (m B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] congruenceSupport c.q c.F c.N m zero B) :
    Γ ⊢[PRAAx] congruenceSupport c.q c.F c.N m zero (inverseUnit c.q c.F c.R c.S c.N B) := by
  have h := congruence_support_power_zero _ _ c.R c.S _ _ _ (pred (pw c.q c.N)) hm hb
  have same : Γ ⊢[PRAAx] inverseUnit c.q c.F c.R c.S c.N B ≐
      jetPower c.q c.F c.R c.S c.N B (pred (pw c.q c.N)) := jet_power_reduced_input c B _
  ipra_rw [same] using [subst_congruenceSupport]
  exact h

variable [ModularCoefficients]

theorem inverse_unit_mul (B : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hb : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S) :
    Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S c.N (inverseUnit c.q c.F c.R c.S c.N B) B ≐
      jetUnit c.q c.F c.R c.S c.N := by
  refine of_jet_exact c ?_ ?_ (inverse_unit c B hn hb)
  · refine (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm.eqTrans ?_
    refine (jet_mul_assoc _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans ?_
    exact jet_mul_congr _ _ _ _ _ (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR) (.eqRefl _)
  · exact (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm.eqTrans
      (jet_unit_square _ _ _ _ _ c.hq c.hF c.hR)

#print axioms inverse_unit_initial
#print axioms inverse_unit_support
#print axioms inverse_unit_mul

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
