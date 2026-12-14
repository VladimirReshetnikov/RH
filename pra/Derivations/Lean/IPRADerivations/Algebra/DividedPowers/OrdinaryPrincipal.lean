import IPRADerivations.Algebra.DividedPowers.OrdinaryDilation
import IPRADerivations.Algebra.FiniteSeries.UnitQuotient
import IPRADerivations.Algebra.FiniteSeries.JetRescaleInitial

/-! # Principal units of the ordinary jet ring

The representative is fixed by the unit and starts with the unit
coefficient. Its inverse is a power computed inside iPRA, so one
can cancel it from a dilation identity while keeping a witness. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

structure Principal (c : TableContext Γ) (T : PTm n) : Prop where
  fixed : Γ ⊢[PRAAx] jetMul c.q c.F c.R c.S c.N T (jetUnit c.q c.F c.R c.S c.N) ≐ T
  init : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S

theorem Principal.unit (c : TableContext Γ) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetUnit c.q c.F c.R c.S c.N) :=
  ⟨jet_unit_square _ _ _ _ _ c.hq c.hF c.hR, jet_unit_at_zero _ _ _ _ _ hN⟩

variable {c : TableContext Γ} {A B : PTm n}

theorem Principal.reduced (ha : Principal c A) : Γ ⊢[PRAAx] reduceTable c A ≐ A :=
  (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm.eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans ha.fixed)

theorem Principal.mul (ha : Principal c A) (hb : Principal c B) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetMul c.q c.F c.R c.S c.N A B) :=
  ⟨(jet_mul_assoc _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
      (jet_mul_congr _ _ _ _ _ (.eqRefl _) hb.fixed),
    jet_mul_unit_at_zero _ _ _ _ _ _ _ c.hq c.hF c.hR hN ha.init hb.init⟩

theorem Principal.power (ha : Principal c A) (k : PTm n) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetPower c.q c.F c.R c.S c.N A k) := by
  constructor
  · exact (jet_mul_comm _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
      (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)
  · refine (jet_power_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) hN).eqTrans ?_
    exact (coeff_power_congr _ _ _ _ ha.init (.eqRefl _)).eqTrans
      (coeff_unit_power _ _ _ _ _ c.hq c.hF c.hR)

theorem Principal.rescale (ha : Principal c A) (z : PTm n) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetRescale c.q c.F c.R c.S c.N z A) := by
  refine ⟨jet_rescale_fixed _ _ _ _ _ _ _ c.hq c.hF c.hR, ?_⟩
  exact (jet_rescale_at _ _ _ _ _ _ _ zero hN).eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) ha.init).eqTrans
      (unit_square _ _ _ _ c.hq c.hF c.hR))

theorem Principal.inverse (ha : Principal c A) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetPower c.q c.F c.R c.S c.N A (pred (pw c.q c.N))) :=
  ha.power _ hN

theorem Principal.quotient (ha : Principal c A) (hb : Principal c B) (hN : Γ ⊢[PRAAx] le one c.N) :
    Principal c (jetQuotient c.q c.F c.R c.S c.N A B) :=
  (hb.inverse hN).mul ha hN

variable [ModularCoefficients]

theorem Principal.inverse_mul (ha : Principal c A) :
    ofJet c (jetPower c.q c.F c.R c.S c.N A (pred (pw c.q c.N))) * ofJet c A = 1 :=
  of_jet_congr c (jet_inverse_power_mul _ _ _ _ _ _ c.hq c.hF c.hR ha.fixed ha.init)

theorem Principal.mul_inverse (ha : Principal c A) :
    ofJet c A * ofJet c (jetPower c.q c.F c.R c.S c.N A (pred (pw c.q c.N))) = 1 :=
  (_root_.mul_comm _ _).trans ha.inverse_mul

theorem Principal.quotient_mul (ha : Principal c A) (hb : Principal c B) :
    ofJet c (jetQuotient c.q c.F c.R c.S c.N A B) * ofJet c B = ofJet c A :=
  (_root_.mul_comm _ _).trans
    (of_jet_congr c (jet_quotient_mul _ _ _ _ _ _ _ c.hq c.hF c.hR ha.fixed hb.fixed hb.init))

theorem IsDilation.of_mul {p : PTm n} {X : Jet c}
    (h : IsDilation c p (X * ofJet c B)) (hb : IsDilation c p (ofJet c B)) (unit : Principal c B) :
    IsDilation c p X := by
  have e := h.mul (hb.power (pred (pw c.q c.N)))
  rwa [_root_.mul_assoc, unit.mul_inverse, _root_.mul_one] at e

#print axioms Principal.unit
#print axioms Principal.reduced
#print axioms Principal.mul
#print axioms Principal.power
#print axioms Principal.rescale
#print axioms Principal.inverse
#print axioms Principal.quotient
#print axioms Principal.inverse_mul
#print axioms Principal.mul_inverse
#print axioms Principal.quotient_mul
#print axioms IsDilation.of_mul

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
