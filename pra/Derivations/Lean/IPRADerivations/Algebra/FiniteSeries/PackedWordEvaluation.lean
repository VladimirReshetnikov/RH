import IPRADerivations.Algebra.FiniteFields.Words.ScanPrefix
import IPRADerivations.Algebra.FiniteFields.Words.SignedEvaluation
import IPRADerivations.Algebra.FiniteSeries.PackedScalarPower
import IPRADerivations.Algebra.FiniteSeries.WordFieldEvaluation

/-! # Evaluating two coefficient vectors in a monic word algebra

The Horner scan reads digits from the top down. Its prefix recurrence
agrees with the sum of ascending powers even for composite moduli and
an empty list of coefficients. The input length is independent of the
degree of the monic relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (pack_bounded_word)
open LeanProofs.IPRA.Algebra.FiniteFields
  (monic_mul_lt monic_scalar_digit scan_prepend_of_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open WordField.OrbitRead (scan subst_scan start)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q d J : PTm n}

theorem pack_monic_scale (a Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] packResidueVector q d (coeffScale q d a Y) ≐
      WordField.mul q d J (rem a q) (packResidueVector q d Y) := by
  rw [CoordinateCoefficients.coordinate_scale]
  have pos := le_trans Common.one_le_two hq
  refine word_ext pos (pack_residue_vector_lt _ _ _ pos) (monic_mul_lt _ _ hq hJ) ?_
  ipra_step [hi] with [hq,hJ,pos] using
    [subst_packResidueVector,subst_scalarVector,WordField.subst_mul,pw,rem]
  ipra_scope i sh Δ shifting [a,Y]
  have p := Common.pos_of_one_le pos
  have small := (div_mod_at (x := a') p).andE₂
  have digit := monic_scalar_digit hq hJ small (pack_residue_vector_lt _ _ Y' pos) hi
  refine (pack_residue_vector_at _ _ _ _ pos hi).eqTrans ?_
  refine (congrAp2 remF (scalar_vector_at _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine (rem_rem' _ p).eqTrans ((rem_mul_rems _ _ p).eqTrans ?_)
  exact (congrAp2 remF (congrMul (.eqRefl _) (pack_residue_vector_at _ _ Y' _ pos hi).eqSymm)
    (.eqRefl _)).eqTrans digit.eqSymm

variable [MonicCoefficients] [PackedMonicCoefficients]

/-- Only the low m digits of A need to agree with the coefficients. -/
theorem scan_eq_packed_eval_of_digits (S Y a A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coef (Syn.shift q) (Syn.shift A) (var 0) ≐ rem (entry (Syn.shift a) (var 0)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scan q d J (packResidueVector q d Y) A m m ≐
      packResidueVector q d (packedEval q d J S Y m a) := by
  unfold packedEval
  ipra_induct_upto m using [subst_scan,subst_packResidueVector,subst_coeffSum,subst_crossData]
  · ipra_rw [start,coeff_sum_zero] using [subst_packResidueVector]
    rw [CoordinateCoefficients.coordinate_zero]
    have pos := le_trans Common.one_le_two hq
    exact (pack_bounded_word q d zero pos (zero_lt_pw pos d)).eqSymm
  · ipra_step [ih,hi] with [hq,hd,hJ] using
      [subst_scan,subst_packResidueVector,subst_coeffSum,subst_crossData,pw]
    ipra_scope i sh Δ shifting [Y,d]
    have pos := le_trans Common.one_le_two hq
    have hx := pack_residue_vector_lt _ d' Y' pos
    have digit := digits.allOpen.wk2.impE hi
    ipra_rw [scan_prepend_of_bounds hq hd hJ hx,digit,ih,coeff_sum_succ,pack_sum _ _ pos,
      monic_eval_term,pack_monic_scale _ _ hq hJ,pack_monic_power _ _ _ hq hd hJ]
      using [WordField.subst_plus,WordField.subst_mul,subst_packResidueVector]
    exact padd_comm _ _ pos _ _

theorem scan_eq_packed_eval (S Y a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] scan q d J (packResidueVector q d Y) (packResidueVector q m a) m m ≐
      packResidueVector q d (packedEval q d J S Y m a) := by
  refine scan_eq_packed_eval_of_digits _ _ _ _ _ hq hd hJ ?_
  ipra_enter [hi] with [hq] using [subst_packResidueVector]
  exact pack_residue_vector_at _ _ _ _ (le_trans Common.one_le_two hq) hi

theorem signed_value_eq_packed_eval (S Y b a c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] WordField.signedValue q d J (packResidueVector q d Y) (packResidueVector q d b)
      (packResidueVector q m a) (packResidueVector q m c) m ≐
      packResidueVector q d (coeffAdd q d (packedEval q d J S Y m a)
        (coeffMul q d J S b (packedEval q d J S Y m c))) := by
  unfold WordField.signedValue
  ipra_rw [scan_eq_packed_eval S Y a m hq hd hJ,scan_eq_packed_eval S Y c m hq hd hJ,
    pack_sum _ _ (le_trans Common.one_le_two hq),pack_monic_product _ _ _ hq hd hJ]
    using [WordField.subst_plus,WordField.subst_mul]

theorem signed_value_eq_scalar_power (r t : PTm 2) (S Y b m x z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] WordField.signedValue q d J (packResidueVector q d Y) (packResidueVector q d b)
      (packResidueVector q m (sequence r m x)) (packResidueVector q m (sequence t m z)) m ≐
      packResidueVector q d (coeffAdd q d (scalarPowerSum r q d J S Y m x)
        (coeffMul q d J S b (scalarPowerSum t q d J S Y m z))) := by
  ipra_rw [scalar_power_sum_eq_packed_eval r,scalar_power_sum_eq_packed_eval t]
    using [subst_packResidueVector,subst_coeffAdd,subst_coeffMul]
  exact signed_value_eq_packed_eval _ _ _ _ _ _ hq hd hJ

#print axioms pack_monic_scale
#print axioms scan_eq_packed_eval_of_digits
#print axioms scan_eq_packed_eval
#print axioms signed_value_eq_packed_eval
#print axioms signed_value_eq_scalar_power

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
