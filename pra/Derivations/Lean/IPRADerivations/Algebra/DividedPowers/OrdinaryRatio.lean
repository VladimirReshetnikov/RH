import IPRADerivations.Algebra.DividedPowers.OrdinaryPrincipal
import IPRADerivations.Algebra.DividedPowers.OrdinaryPower

/-! # Quotients by a power of a principal series

Use a fixed inverse table and vary the exponent. This keeps
both the norm and the mixed exponent as natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def weightRatio (q F R S N A B j : PTm n) :=
  let P := jetPower q F R S N
  jetMul q F R S N A (P (P B (pred (pw q N))) j)
omit [Coefficients] in
ipra_subst weightRatio [subst_jetMul,subst_jetPower,pw]

def thetaRatio (q F R S N T z j : PTm n) :=
  weightRatio q F R S N (jetRescale q F R S N z T) T j
omit [Coefficients] in
ipra_subst thetaRatio [subst_weightRatio,subst_jetRescale]

variable {c : TableContext Γ} {A B : PTm n}

theorem Principal.weight_ratio (ha : Principal c A) (hb : Principal c B)
    (j : PTm n) (hn : Γ ⊢[PRAAx] le one c.N) :
    Principal c (weightRatio c.q c.F c.R c.S c.N A B j) :=
  ha.mul ((hb.inverse hn).power j hn) hn

theorem Principal.theta_ratio (ha : Principal c A) (z j : PTm n) (hn : Γ ⊢[PRAAx] le one c.N) :
    Principal c (thetaRatio c.q c.F c.R c.S c.N A z j) :=
  (ha.rescale z hn).weight_ratio ha j hn

variable [ModularCoefficients]

theorem weight_ratio_mul (A j : PTm n) (hb : Principal c B) :
    ofJet c (weightRatio c.q c.F c.R c.S c.N A B j) * jetPow c (ofJet c B) j = ofJet c A := by
  let I := jetPower c.q c.F c.R c.S c.N B (pred (pw c.q c.N))
  change ofJet c A * jetPow c (ofJet c I) j * jetPow c (ofJet c B) j = _
  rw [_root_.mul_assoc, ← jetPow_mul, show ofJet c I * ofJet c B = 1 from hb.inverse_mul,
    jetPow_unit, _root_.mul_one]

theorem weight_ratio_of_mul (j : PTm n) (hb : Principal c B) {U : Jet c}
    (eq : ofJet c A = jetPow c (ofJet c B) j * U) :
    ofJet c (weightRatio c.q c.F c.R c.S c.N A B j) = U := by
  let I := jetPower c.q c.F c.R c.S c.N B (pred (pw c.q c.N))
  change ofJet c A * jetPow c (ofJet c I) j = U
  rw [eq, _root_.mul_comm, ← _root_.mul_assoc, ← jetPow_mul,
    show ofJet c I * ofJet c B = 1 from hb.inverse_mul, jetPow_unit, _root_.one_mul]

theorem theta_ratio_mul (z j : PTm n) (ha : Principal c A) :
    ofJet c (thetaRatio c.q c.F c.R c.S c.N A z j) * jetPow c (ofJet c A) j =
      jetRescaleHom c z (ofJet c A) :=
  weight_ratio_mul _ j ha

#print axioms Principal.weight_ratio
#print axioms Principal.theta_ratio
#print axioms weight_ratio_mul
#print axioms weight_ratio_of_mul
#print axioms theta_ratio_mul

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
