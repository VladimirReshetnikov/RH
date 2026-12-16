import IPRADerivations.Algebra.FiniteSeries.ScalarJetProduct
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Algebra.FiniteSeries.TopVanishing

/-! # Powers of a scalar jet do not see the relation

`scalarPow N A m` is the `m`-th convolution power of a number sequence,
computed by recursion from `unitSeq N = (1, 0, 0, …)`. In every monic packet
with modular scalars, `jetPower` of the scalar image of `A` is the scalar
image of `scalarPow N A m` (`jet_power_image`). The right side contains no
relation, so the power is the same jet in every such packet of the same
modulus and degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def unitSeqBody : PTm 2 := monus one (var 0)

/-- The number sequence `(1, 0, 0, …)` of length `N`. -/
def unitSeq (N : PTm n) := sequence unitSeqBody N zero
omit [Coefficients] [ModularCoefficients] in
ipra_subst unitSeq [subst_sequence]

omit [Coefficients] [ModularCoefficients] in
theorem unit_seq_at (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (unitSeq N) i ≐ monus one i :=
  (sequence_decode _ hi).eqTrans (by ipra_eval [unitSeqBody])

private def powStart : PTm 1 := unitSeq (fstT (var 0))

private def powStep : PTm 3 := scalarConv (fstT (var 2)) (var 1) (sndT (var 2))

/-- The `m`-th convolution power of `A`, at length `N`. -/
def scalarPow (N A m : PTm n) := ap2 (rec2 powStart powStep) m (pairT N A)
omit [Coefficients] [ModularCoefficients] in
ipra_subst scalarPow [subst_ap2]

omit [Coefficients] [ModularCoefficients] in
theorem scalar_pow_zero (N A : PTm n) : Γ ⊢[PRAAx] scalarPow N A zero ≐ unitSeq N := by
  refine (rec2_zero powStart powStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 powStart (pairT N A) ≐ _
  ipra_eval [inst1,powStart,subst_unitSeq]

omit [Coefficients] [ModularCoefficients] in
theorem scalar_pow_succ (N A m : PTm n) :
    Γ ⊢[PRAAx] scalarPow N A (succ m) ≐ scalarConv N (scalarPow N A m) A := by
  refine (rec2_succ powStart powStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 powStep m (scalarPow N A m) (pairT N A) ≐ _
  ipra_eval [powStep,subst_scalarConv]

variable [MonicCoefficients]

theorem scale_one_basis (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (basis q F zero) ≐ basis q F zero := by
  have pos := le_trans Common.one_le_two hq
  have ub := MonicCoefficients.unit_basis q F R S hq hF hR
  have sq := unit_square q F R S hq hF hR
  refine (scalar_right_congr q F one (sq.eqTrans ub).eqSymm).eqTrans ?_
  exact (one_product q F R S _ _ pos).eqTrans (sq.eqTrans ub)

theorem unit_image_at (q F R S N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (scalarImage q F N (unitSeq N)) i ≐ entry (jetUnit q F R S N) i := by
  have pos := le_trans Common.one_le_two hq
  refine (scalar_image_at q F N _ i hi).eqTrans ((scale_scalar_congr q F _ (unit_seq_at N i hi)).eqTrans ?_)
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR,hi,pos]
  · have hN : _ ⊢[PRAAx] le one N := le_congr (congrSucc z) (.eqRefl _) hi
    refine (scale_scalar_congr q F _ (congrMonus (.eqRefl one) z)).eqTrans ?_
    refine (scale_scalar_congr q F _ (monus_zero one)).eqTrans ((scale_one_basis q F R S hq hF hR).eqTrans ?_)
    exact ((MonicCoefficients.unit_basis q F R S hq hF hR).eqSymm.eqTrans
      (jet_unit_at_zero q F R S N hN).eqSymm).eqTrans (entry_congr (.eqRefl _) z.eqSymm)
  · have hpos : _ ⊢[PRAAx] lt zero i := lt_congr (.eqRefl _) s.eqSymm (Common.lt_succ_of_le (zero_le _))
    refine (scale_scalar_congr q F _ (congrMonus (.eqRefl one) s)).eqTrans ?_
    refine (scale_scalar_congr q F _ ((succ_monus_succ zero _).eqTrans (zero_monus _))).eqTrans ((scale_by_zero q F _ pos).eqTrans ?_)
    exact (jet_vanish_above_at _ _ _ _ _ _ (jet_const_vanish_above q F N (coeffUnit q F R S)) hi hpos).eqSymm

theorem unit_image (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetUnit q F R S N ≐ scalarImage q F N (unitSeq N) := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetUnit,subst_scalarImage,subst_unitSeq]
  exact (unit_image_at _ _ _ _ _ (var 0) hq hF hR hi).eqSymm

theorem scalar_image_congr (q F N : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarImage q F N A ≐ scalarImage q F N B := by
  ipra_rw [h] using [subst_scalarImage]

/-- Powers of a scalar image are scalar images, the same in every packet. -/
theorem jet_power_image (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (scalarImage q F N A) m ≐ scalarImage q F N (scalarPow N A m) := by
  have base := (jet_power_zero (Γ := Γ) q F R S N (scalarImage q F N A)).eqTrans
    ((unit_image q F R S N hq hF hR).eqTrans (scalar_image_congr q F N (scalar_pow_zero N A).eqSymm))
  ipra_induct m using [subst_jetPower,subst_scalarImage,subst_scalarPow]
  · exact base
  · ipra_step [ih] with [base,hq,hF,hR] using [subst_jetPower,subst_scalarImage,subst_scalarPow]
    exact (jet_power_succ _ _ _ _ _ _ _).eqTrans ((jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      ((jet_mul_image _ _ _ _ _ _ _ hq hF hR).eqTrans (scalar_image_congr _ _ _ (scalar_pow_succ _ _ _).eqSymm)))

#print axioms unit_image
#print axioms jet_power_image

end LeanProofs.IPRA.Algebra.FiniteSeries
