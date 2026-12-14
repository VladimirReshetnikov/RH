import IPRADerivations.Algebra.DividedPowers.CurveNormalization
import IPRADerivations.Algebra.FiniteSeries.BinomialProduct
import IPRADerivations.Algebra.FiniteSeries.BinomialMap

/-! # A coefficient map preserves the two coordinate updates

Only the X prefix enters the quadratic term. Matching normalized
Y rows suffices for the scalar in the first equation. Neither
equation needs the auxiliary coordinates V and T. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveMapped (f : PTm 2) (x A B i : PTm n) :=
  inst2 f (inst2 readX i A) x ≐ inst2 readX i B ⋏
    inst2 f (inst2 readY i A) x ≐ inst2 readY i B
ipra_subst curveMapped [subst_inst2]

def curveMappedThrough (f : PTm 2) (x A B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    curveMapped f (Syn.shift x) (Syn.shift A) (Syn.shift B) (var 0))
ipra_subst curveMappedThrough [subst_curveMapped,Syn.subst_shift,Syn.shift_subst]

theorem curve_mapped_at {f : PTm 2} {x A B m i : PTm n}
    (rows : Γ ⊢[PRAAx] curveMappedThrough f x A B m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] curveMapped f x A B i := by
  ipra_elim rows at i with [Common.lt_succ_of_le hi] using [curveMappedThrough,subst_curveMapped]

variable [Coefficients]

private theorem map_unit_row (f : PTm 2) (q D R S J r s x i : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (inst2 constantBody i (constantData q D (coeffUnit q D R S))) x ≐
      inst2 constantBody i (constantData q J (coeffUnit q J r s)) := by
  ipra_cases (zero_or_succ i) as [z,k] with [h]
  · ipra_rw [z,constant_zero,constant_zero] using [subst_inst2]
    exact h.andE₂.andE₁
  · ipra_rw [k,constant_succ,constant_succ] using [subst_inst2]
    exact h.andE₁

variable [ModularCoefficients]

theorem coeff_map_scale_to (f : PTm 2) (q D R S J r s x m U V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (left : Γ ⊢[PRAAx] coeffScale q D one U ≐ U)
    (right : Γ ⊢[PRAAx] coeffScale q J one V ≐ V)
    (row : Γ ⊢[PRAAx] inst2 f U x ≐ V) :
    Γ ⊢[PRAAx] inst2 f (coeffScale q D m U) x ≐ coeffScale q J m V := by
  refine (coeff_map_scale_of_one f _ _ _ _ _ _ _ _ _ _ _ hq hq h ?_).eqTrans (scalar_right_congr _ _ _ row)
  exact (congrInst2 f left (.eqRefl _)).eqTrans
    (row.eqTrans ((scalar_right_congr _ _ _ row).eqTrans right).eqSymm)

theorem curve_map_step {f : PTm 2} {q D R S J r s x a b c N A B i : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q J r s (inst2 f a x) c N B)
    (rows : Γ ⊢[PRAAx] curveMappedThrough f x A B i) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] curveMapped f x A B (succ i) := by
  have pos := le_trans Common.one_le_two hq
  have row := curve_mapped_at rows (le_refl i)
  have sa := curve_equations_at ha hi
  have sb := curve_equations_at hb hi
  refine .andI ?_ ?_
  · refine (congrInst2 f (readX_row sa) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (readX_row sb).eqSymm)
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ?_ ?_)
    · exact coeff_map_scale_to f _ _ _ _ _ _ _ _ _ _ _ pos h
        (curve_y_normal hq hD hR ha (le_of_lt hi)) (curve_y_normal hq hJ hr hb (le_of_lt hi)) row.andE₂
    · exact (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) row.andE₁)
  · have xx : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
        inst2 f (inst2 readX (var 0) (Syn.shift A)) (Syn.shift x) ≐ inst2 readX (var 0) (Syn.shift B)) := by
      ipra_enter [hj] with [rows] using [subst_curveMappedThrough]
      exact (curve_mapped_at rows hj).andE₁
    have sq := coeff_map_binomial_of_hom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos pos h xx xx
    refine (congrInst2 f (readY_row sa) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (readY_row sb).eqSymm)
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ?_ ?_)
    · refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
        (sum_congr _ _ (map_unit_row _ _ _ _ _ _ _ _ _ _ h) ?_)
      exact coeff_map_scale_to f _ _ _ _ _ _ _ _ _ _ _ pos h
        (binomial_scale_one _ _ _ _ _ _ _ _ _ pos) (binomial_scale_one _ _ _ _ _ _ _ _ _ pos) sq
    · refine (coeff_map_scaled_product f _ _ _ _ _ _ _ _ _ _ _ _ pos pos h).eqTrans ?_
      exact scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) row.andE₂)

#print axioms coeff_map_scale_to
#print axioms curve_mapped_at
#print axioms curve_map_step

end LeanProofs.IPRA.Algebra.DividedPowers
