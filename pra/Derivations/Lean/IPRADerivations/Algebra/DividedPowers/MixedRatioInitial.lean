import IPRADerivations.Algebra.DividedPowers.MixedRatio

/-! # Initial values of the mixed ratio

The mixed exponent vanishes on each axis. At (1, 1) the correction
removes the entire grid ratio. The remaining initial value at (0, 1)
is the single theta ratio of speed α and weight δ. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {c : TableContext Γ} {T : PTm n}

theorem Principal.rescale_zero (ht : Principal c T) :
    Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S c.N (coeffZero c.q c.F) T ≐
      jetUnit c.q c.F c.R c.S c.N := by
  have h0 := ht.init
  have e := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [h0,e] using [subst_jetRescale,subst_jetUnit,subst_coeffZero,
    subst_coeffUnit,subst_entry,subst_coeffMul]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [h0,e]
  · ipra_rw [z,coeff_power_zero,h0,constant_zero] using
      [subst_coeffPower,subst_coeffMul,subst_entry,subst_inst2]
    exact e
  · ipra_rw [s,coeff_power_succ,empty_product,empty_left_product,constant_succ] using
      [subst_coeffPower,subst_coeffMul,subst_entry,subst_inst2]

variable [ModularCoefficients]

theorem grid_ratio_zero_one (c : TableContext Γ) (T α δ : PTm n)
    (hα : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α) :
    ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ zero one) =
      ofJet c (thetaRatio c.q c.F c.R c.S c.N T α δ) := by
  have norm : Γ ⊢[PRAAx] mixedNorm δ zero one ≐ δ := by unfold mixedNorm; ipra_ring
  apply of_jet_congr
  unfold gridRatio
  ipra_rw [mixed_speed_zero_one _ _ _ _ _ c.hq c.hF c.hR hα, norm] using [subst_thetaRatio]

private theorem mixed_ratio_of_zero (α δ l m : PTm n)
    (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) (cross : Γ ⊢[PRAAx] mixedTerm l m ≐ zero) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l m) =
      ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ l m) := by
  have h := mixed_ratio_mul α δ l m ht hn
  dsimp only at h
  rwa [jetPow_congr c _ cross, jetPow_zero, _root_.mul_one] at h

theorem mixed_ratio_right_zero (α δ l : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ l zero) =
      ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ l zero) :=
  mixed_ratio_of_zero α δ l zero ht hn (mul_zero l)

theorem mixed_ratio_zero_one (α δ : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ zero one) =
      ofJet c (gridRatio c.q c.F c.R c.S c.N T α δ zero one) :=
  mixed_ratio_of_zero α δ zero one ht hn (zero_mul one)

theorem mixed_ratio_zero_zero (α δ : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ zero zero) = 1 := by
  have norm : Γ ⊢[PRAAx] mixedNorm δ zero zero ≐ zero := by unfold mixedNorm; ipra_ring
  rw [mixed_ratio_right_zero α δ zero ht hn]
  refine weight_ratio_of_mul _ ht ?_
  rw [jetPow_congr c _ norm, jetPow_zero, _root_.mul_one]
  exact of_jet_congr c ((jet_rescale_congr _ _ _ _ _
    (mixed_speed_zero_zero _ _ _ _ _ (table_modulus_pos c)) (.eqRefl _)).eqTrans ht.rescale_zero)

theorem mixed_ratio_one_zero (α δ : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ one zero) = 1 := by
  have norm : Γ ⊢[PRAAx] mixedNorm δ one zero ≐ one := by unfold mixedNorm; ipra_ring
  rw [mixed_ratio_right_zero α δ one ht hn]
  refine weight_ratio_of_mul _ ht ?_
  rw [jetPow_congr c _ norm, jetPow_one, _root_.mul_one]
  refine of_jet_congr c ((jet_rescale_congr _ _ _ _ _
    (mixed_speed_one_zero _ _ _ _ _ c.hq c.hF c.hR) (.eqRefl _)).eqTrans ?_)
  exact (jet_rescale_unit _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ht.reduced

theorem mixed_ratio_one_one (α δ : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    ofJet c (mixedRatio c.q c.F c.R c.S c.N T α δ one one) = 1 := by
  refine weight_ratio_of_mul _ (ht.grid_ratio α δ one one hn) ?_
  rw [jetPow_congr c _ (mixed_term_special one), jetPow_one, _root_.mul_one]

#print axioms Principal.rescale_zero
#print axioms grid_ratio_zero_one
#print axioms mixed_ratio_right_zero
#print axioms mixed_ratio_zero_one
#print axioms mixed_ratio_zero_zero
#print axioms mixed_ratio_one_zero
#print axioms mixed_ratio_one_one

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
