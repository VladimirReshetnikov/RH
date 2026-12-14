import IPRADerivations.Algebra.DividedPowers.OrdinaryRescale
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation
import IPRADerivations.Algebra.FiniteSeries.JetRescaleIteration

/-! # The image of a natural dilation in the ordinary jet ring

Membership is witnessed by an actual finite coefficient table. The
arbitrary exponent in the internal power program may be nonstandard.
Reducing the input leaves that program's output unchanged, so the
choice of representative never affects the power. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem jet_power_reduced_input (A k : PTm n) :
    let pow := jetPower c.q c.F c.R c.S c.N
    Γ ⊢[PRAAx] pow (reduceTable c A) k ≐ pow A k := by
  refine (jet_act_power _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (coeff_unit_power _ _ _ _ _ c.hq c.hF c.hR) (.eqRefl _)).eqTrans ?_
  exact (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm.eqTrans
    (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem jet_power_of_eq (k : PTm n) {A B : PTm n} (h : ofJet c A = ofJet c B) :
    Γ ⊢[PRAAx] jetPower c.q c.F c.R c.S c.N A k ≐ jetPower c.q c.F c.R c.S c.N B k :=
  (jet_power_reduced_input c A k).eqSymm.eqTrans
    ((jet_power_congr _ _ _ _ _ ((of_jet_eq c).1 h) (.eqRefl k)).eqTrans
      (jet_power_reduced_input c B k))

def IsDilation (p : PTm n) (A : Jet c) : Prop :=
  ∃ W : PTm n, ofJet c (jetDilation c.q c.F c.N p W) = A

theorem of_jet_dilation (p W : PTm n) :
    IsDilation c p (ofJet c (jetDilation c.q c.F c.N p W)) := ⟨W, rfl⟩

theorem IsDilation.one (p : PTm n) : IsDilation c p 1 :=
  ⟨jetUnit c.q c.F c.R c.S c.N, of_jet_congr c (jet_dilation_unit _ _ _ _ _ _ c.hq c.hF c.hR)⟩

theorem IsDilation.zero (p : PTm n) : IsDilation c p 0 := by
  refine ⟨jetZero c.q c.F c.N, of_jet_congr c ?_⟩
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetDilation,subst_jetZero]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans (scalar_zero_vec _ _ _)

variable {c} {p : PTm n} {A B : Jet c}

theorem IsDilation.mul (ha : IsDilation c p A) (hb : IsDilation c p B) :
    IsDilation c p (A * B) := by
  obtain ⟨U, rfl⟩ := ha
  obtain ⟨V, rfl⟩ := hb
  exact ⟨jetMul c.q c.F c.R c.S c.N U V,
    of_jet_congr c (jet_dilation_mul _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF)⟩

theorem IsDilation.add (ha : IsDilation c p A) (hb : IsDilation c p B) :
    IsDilation c p (A + B) := by
  obtain ⟨U, rfl⟩ := ha
  obtain ⟨V, rfl⟩ := hb
  refine ⟨jetAdd c.q c.F c.N U V, of_jet_congr c ?_⟩
  have hq := table_modulus_pos c
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetDilation,subst_jetAdd]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (jet_dilation_at _ _ _ _ _ _ hi).eqSymm (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)

theorem IsDilation.neg (ha : IsDilation c p A) : IsDilation c p (-A) := by
  obtain ⟨U, rfl⟩ := ha
  refine ⟨jetScale c.q c.F c.N (pred c.q) U, of_jet_congr c ?_⟩
  have hq := table_modulus_pos c
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetDilation,subst_jetScale]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (jet_dilation_at _ _ _ _ _ _ hi).eqSymm)
  ipra_rw [scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,mul_comm] using [subst_coeffScale]

theorem IsDilation.power {T : PTm n} (ht : IsDilation c p (ofJet c T)) (k : PTm n) :
    IsDilation c p (ofJet c (jetPower c.q c.F c.R c.S c.N T k)) := by
  obtain ⟨W, hw⟩ := ht
  exact ⟨jetPower c.q c.F c.R c.S c.N W k, of_jet_congr c
    ((jet_dilation_power _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans (jet_power_of_eq c k hw))⟩

variable [ModularCoefficients]

theorem IsDilation.sub (ha : IsDilation c p A) (hb : IsDilation c p B) :
    IsDilation c p (A - B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem IsDilation.rescale (ha : IsDilation c p A) (z : PTm n) :
    IsDilation c p (jetRescaleHom c z A) := by
  obtain ⟨W, rfl⟩ := ha
  exact ⟨jetRescale c.q c.F c.R c.S c.N z W,
    of_jet_congr c (jet_rescale_dilation _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqSymm⟩

#print axioms jet_power_reduced_input
#print axioms jet_power_of_eq
#print axioms of_jet_dilation
#print axioms IsDilation.one
#print axioms IsDilation.zero
#print axioms IsDilation.mul
#print axioms IsDilation.add
#print axioms IsDilation.neg
#print axioms IsDilation.power
#print axioms IsDilation.sub
#print axioms IsDilation.rescale

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
