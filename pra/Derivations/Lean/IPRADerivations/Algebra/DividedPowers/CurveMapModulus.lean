import IPRADerivations.Algebra.DividedPowers.CurveMap
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Transport of a curve history along a coefficient map that changes the modulus

`CurveMapStep` and `CurveMap` transport the two coordinates of a curve history
along a coefficient homomorphism between two packets with the same modulus.
The same proofs work when the target packet has another modulus `Q`, for
example for the reduction of a packet modulo `p^k` to a packet modulo `p^j`:
the lemmas they call (`coeff_map_scale_of_one`, `coeff_map_binomial_of_hom`,
`coeff_map_scaled_product`) already take the two moduli separately. One
hypothesis is new: the curve equation contains the scalar `q − 1`, so the
target modulus must satisfy `(q − 1) mod Q = Q − 1`, which holds when `Q ∣ q`.

`curve_map_step_modulus`, `curve_map_prefix_modulus` and
`jet_map_curve_pair_modulus` are these statements with the modulus of the
target as a separate parameter; `jet_map_curve_y_modulus` is the form for the
second coordinate, which the translated coordinate reads. -/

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

private theorem extend_mapped_modulus {f : PTm 2} {x A B m : PTm n}
    (prior : Γ ⊢[PRAAx] curveMappedThrough f x A B m)
    (last : Γ ⊢[PRAAx] curveMapped f x A B (succ m)) :
    Γ ⊢[PRAAx] curveMappedThrough f x A B (succ m) := by
  unfold curveMappedThrough
  ipra_enter [hj] with [prior,last] using [subst_curveMappedThrough,subst_curveMapped]
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [small,eq] with [prior,last]
  · exact curve_mapped_at prior (Common.le_of_lt_succ small)
  · ipra_rw [eq] using [subst_curveMapped]
    exact last

variable [Coefficients]

private theorem scale_congr_scalar (q F A : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

private theorem map_unit_row_modulus (f : PTm 2) (q Q D R S J r s x i : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x) :
    Γ ⊢[PRAAx] inst2 f (inst2 constantBody i (constantData q D (coeffUnit q D R S))) x ≐
      inst2 constantBody i (constantData Q J (coeffUnit Q J r s)) := by
  ipra_cases (zero_or_succ i) as [z,k] with [h]
  · ipra_rw [z,constant_zero,constant_zero] using [subst_inst2]
    exact h.andE₂.andE₁
  · ipra_rw [k,constant_succ,constant_succ] using [subst_inst2]
    exact h.andE₁

variable [ModularCoefficients]

/-- A coefficient map between packets of moduli `q` and `Q` commutes with scaling of reduced vectors. -/
theorem coeff_map_scale_modulus (f : PTm 2) (q Q D R S J r s x m U V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x)
    (left : Γ ⊢[PRAAx] coeffScale q D one U ≐ U)
    (right : Γ ⊢[PRAAx] coeffScale Q J one V ≐ V)
    (row : Γ ⊢[PRAAx] inst2 f U x ≐ V) :
    Γ ⊢[PRAAx] inst2 f (coeffScale q D m U) x ≐ coeffScale Q J m V := by
  refine (coeff_map_scale_of_one f _ _ _ _ _ _ _ _ _ _ _ hq hQ h ?_).eqTrans (scalar_right_congr _ _ _ row)
  exact (congrInst2 f left (.eqRefl _)).eqTrans
    (row.eqTrans ((scalar_right_congr _ _ _ row).eqTrans right).eqSymm)

theorem curve_map_step_modulus {f : PTm 2} {q Q D R S J r s x a b c N A B i : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hQ : Γ ⊢[PRAAx] le two Q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) Q ≐ pred Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw Q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations Q J r s (inst2 f a x) c N B)
    (rows : Γ ⊢[PRAAx] curveMappedThrough f x A B i) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] curveMapped f x A B (succ i) := by
  have pos := le_trans Common.one_le_two hq
  have posQ := le_trans Common.one_le_two hQ
  have row := curve_mapped_at rows (le_refl i)
  have sa := curve_equations_at ha hi
  have sb := curve_equations_at hb hi
  refine .andI ?_ ?_
  · refine (congrInst2 f (readX_row sa) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (readX_row sb).eqSymm)
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ?_ ?_)
    · exact coeff_map_scale_modulus f _ _ _ _ _ _ _ _ _ _ _ _ pos posQ h
        (curve_y_normal hq hD hR ha (le_of_lt hi)) (curve_y_normal hQ hJ hr hb (le_of_lt hi)) row.andE₂
    · exact (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) row.andE₁)
  · have xx : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift i) ⟶
        inst2 f (inst2 readX (var 0) (Syn.shift A)) (Syn.shift x) ≐ inst2 readX (var 0) (Syn.shift B)) := by
      ipra_enter [hj] with [rows] using [subst_curveMappedThrough]
      exact (curve_mapped_at rows hj).andE₁
    have sq := coeff_map_binomial_of_hom f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos posQ h xx xx
    refine (congrInst2 f (readY_row sa) (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (readY_row sb).eqSymm)
    refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans (sum_congr _ _ ?_ ?_)
    · refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
        (sum_congr _ _ (map_unit_row_modulus _ _ _ _ _ _ _ _ _ _ _ h) ?_)
      exact coeff_map_scale_modulus f _ _ _ _ _ _ _ _ _ _ _ _ pos posQ h
        (binomial_scale_one _ _ _ _ _ _ _ _ _ pos) (binomial_scale_one _ _ _ _ _ _ _ _ _ posQ) sq
    · refine (coeff_map_scaled_product f _ _ _ _ _ _ _ _ _ _ _ _ pos posQ h).eqTrans ?_
      refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (.eqRefl _) row.andE₂)).eqTrans ?_
      exact (coeff_scale_rem _ _ _ _ posQ).eqTrans (scale_congr_scalar _ _ _ hpred)

theorem curve_map_prefix_modulus {f : PTm 2} {q Q D R S J r s x a b c N A B : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hQ : Γ ⊢[PRAAx] le two Q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) Q ≐ pred Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw Q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations Q J r s (inst2 f a x) c N B) :
    Γ ⊢[PRAAx] curveMappedThrough f x A B N := by
  ipra_binduct_upto N using [subst_curveMappedThrough]
  · have init : Γ ⊢[PRAAx] curveMapped f x A B zero := by
      refine .andI ?_ ?_
      · exact (congrInst2 f (readX_row ha.andE₁) (.eqRefl _)).eqTrans
          (h.andE₁.eqTrans (readX_row hb.andE₁).eqSymm)
      · exact (congrInst2 f (readY_row ha.andE₁) (.eqRefl _)).eqTrans
          (h.andE₁.eqTrans (readY_row hb.andE₁).eqSymm)
    unfold curveMappedThrough
    ipra_enter [hi] with [init] using [subst_curveMapped]
    ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le _)] using [subst_curveMapped]
    exact init
  · ipra_step [ih,hi] with [hq,hQ,hpred,hD,hR,hJ,hr,h,ha,hb] using
      [subst_curveMappedThrough,subst_coeffHom,subst_curveEquations,subst_inst2,pw]
    exact extend_mapped_modulus ih (curve_map_step_modulus hq hQ hpred hD hR hJ hr h ha hb ih hi)

theorem jet_map_curve_pair_modulus (f : PTm 2) (q Q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hQ : Γ ⊢[PRAAx] le two Q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) Q ≐ pred Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw Q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x) :
    let A := curveHistory q D R S a b d
    let B := curveHistory Q J r s (inst2 f a x) c d
    let img := fun g => jetMap f (succ d) x (sequence g (succ d) A)
    Γ ⊢[PRAAx] img readX ≐ sequence readX (succ d) B ⋏ img readY ≐ sequence readY (succ d) B := by
  have rows := curve_map_prefix_modulus hq hQ hpred hD hR hJ hr h
    (curve_history_equations _ _ _ _ a b d) (curve_history_equations _ _ _ _ _ c d)
  refine .andI ?_ ?_
  · refine sequence_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [rows] using [subst_curveMappedThrough,subst_sequence,subst_curveHistory,subst_inst2]
    refine (jet_map_body f _ _ _).eqTrans ?_
    exact (congrInst2 f (sequence_decode readX hi) (.eqRefl _)).eqTrans
      (curve_mapped_at rows (Common.le_of_lt_succ hi)).andE₁
  · refine sequence_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] with [rows] using [subst_curveMappedThrough,subst_sequence,subst_curveHistory,subst_inst2]
    refine (jet_map_body f _ _ _).eqTrans ?_
    exact (congrInst2 f (sequence_decode readY hi) (.eqRefl _)).eqTrans
      (curve_mapped_at rows (Common.le_of_lt_succ hi)).andE₂

/-- The second coordinate of a curve history under a coefficient map that changes the modulus;
the image of the auxiliary input `b` may be any `c`. -/
theorem jet_map_curve_y_modulus (f : PTm 2) (q Q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hQ : Γ ⊢[PRAAx] le two Q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) Q ≐ pred Q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw Q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S Q J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (sequence readY (succ d) (curveHistory q D R S a b d)) ≐
      sequence readY (succ d) (curveHistory Q J r s (inst2 f a x) c d) :=
  (jet_map_curve_pair_modulus f _ _ _ _ _ _ _ _ _ _ _ _ _ hq hQ hpred hD hR hJ hr h).andE₂

#print axioms coeff_map_scale_modulus
#print axioms curve_map_step_modulus
#print axioms curve_map_prefix_modulus
#print axioms jet_map_curve_pair_modulus
#print axioms jet_map_curve_y_modulus

end LeanProofs.IPRA.Algebra.DividedPowers
