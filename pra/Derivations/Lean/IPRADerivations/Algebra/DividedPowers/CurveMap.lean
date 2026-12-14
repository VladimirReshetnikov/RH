import IPRADerivations.Algebra.DividedPowers.CurveMapStep

/-! # Transport both coordinates of a curve history

Induct on the number of matched rows. The image of the input b
can be replaced by an arbitrary c, since only the auxiliary equations
read this parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem extend_mapped {f : PTm 2} {x A B m : PTm n}
    (prior : Γ ⊢[PRAAx] curveMappedThrough f x A B m)
    (last : Γ ⊢[PRAAx] curveMapped f x A B (succ m)) :
    Γ ⊢[PRAAx] curveMappedThrough f x A B (succ m) := by
  unfold curveMappedThrough
  ipra_enter [hj] with [prior,last] using [subst_curveMappedThrough,subst_curveMapped]
  ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ hj)) as [small,eq] with [prior,last]
  · exact curve_mapped_at prior (Common.le_of_lt_succ small)
  · ipra_rw [eq] using [subst_curveMapped]
    exact last

variable [Coefficients] [ModularCoefficients]

theorem curve_map_prefix {f : PTm 2} {q D R S J r s x a b c N A B : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (ha : Γ ⊢[PRAAx] curveEquations q D R S a b N A)
    (hb : Γ ⊢[PRAAx] curveEquations q J r s (inst2 f a x) c N B) :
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
  · ipra_step [ih,hi] with [hq,hD,hR,hJ,hr,h,ha,hb] using
      [subst_curveMappedThrough,subst_coeffHom,subst_curveEquations,subst_inst2,pw]
    exact extend_mapped ih (curve_map_step hq hD hR hJ hr h ha hb ih hi)

theorem jet_map_curve_pair (f : PTm 2) (q D R S J r s x a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    let A := curveHistory q D R S a b d
    let B := curveHistory q J r s (inst2 f a x) c d
    let img := fun g => jetMap f (succ d) x (sequence g (succ d) A)
    Γ ⊢[PRAAx] img readX ≐ sequence readX (succ d) B ⋏ img readY ≐ sequence readY (succ d) B := by
  have rows := curve_map_prefix hq hD hR hJ hr h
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

theorem jet_map_curve_x (f : PTm 2) (q D R S J r s x a b d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (sequence readX (succ d) (curveHistory q D R S a b d)) ≐
      sequence readX (succ d) (curveHistory q J r s (inst2 f a x) (inst2 f b x) d) :=
  (jet_map_curve_pair f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr h).andE₁

theorem jet_map_curve_y (f : PTm 2) (q D R S J r s x a b d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (h : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] jetMap f (succ d) x (sequence readY (succ d) (curveHistory q D R S a b d)) ≐
      sequence readY (succ d) (curveHistory q J r s (inst2 f a x) (inst2 f b x) d) :=
  (jet_map_curve_pair f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hJ hr h).andE₂

#print axioms curve_map_prefix
#print axioms jet_map_curve_pair
#print axioms jet_map_curve_x
#print axioms jet_map_curve_y

end LeanProofs.IPRA.Algebra.DividedPowers
