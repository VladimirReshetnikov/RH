import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPoint

/-! Two nested exponent vectors encode the power at height h+1,
direction i. Every other height has total degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def heightPointBody : PTm 2 :=
  let x := sndT (var 1)
  pointPowers (var 0) (fstT x) (eqb (fstT (var 1)) (pred (var 0)) * sndT x)

def heightPoint (N h i q : PTm n) :=
  sequence heightPointBody (succ N) (pairT h (pairT i q))
ipra_subst heightPoint

theorem height_point_at (N h i q j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (heightPoint N h i q) (succ j) ≐ pointPowers (succ j) i (eqb h j*q) := by
  refine (sequence_decode _ (Order.lt_succ_of_le hj)).eqTrans ?_
  refine Prf.eqTrans (t := pointPowers (succ j) i (eqb h (pred (succ j))*q)) ?_ ?_
  · ipra_eval [heightPointBody,subst_pointPowers,PTm.subst_pred]
  ipra_rw [pred_succ] using [subst_pointPowers]

theorem height_point_here (N h i q : PTm n) (hh : Γ ⊢[PRAAx] lt h N) :
    Γ ⊢[PRAAx] entry (heightPoint N h i q) (succ h) ≐ pointPowers (succ h) i q := by
  refine (height_point_at _ _ _ _ _ hh).eqTrans ?_
  ipra_rw [eqb_of_eq (Prf.eqRefl h),one_mul] using [subst_pointPowers]

theorem height_point_degree_at (N h i q j : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ h))
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (heightDegrees (heightPoint N h i q) N) j ≐ eqb h j*q := by
  refine (height_degree_at _ _ _ hj).eqTrans ?_
  ipra_rw [height_point_at _ _ _ _ _ hj] using [totalDegree]
  ipra_cases (lt_or_le i (succ j)) as [yes,no] with [hi]
  · exact point_degree _ _ _ yes
  refine (point_degree_eq _ _ _).eqTrans ((sum_delta_zero _ no).eqTrans ?_)
  have ne : (le (succ j) i :: Γ) ⊢[PRAAx] neg (h ≐ j) := by
    refine .impI (le_lt_absurd _ no.wk ?_)
    exact lt_congr (.eqRefl _) (congrSucc Prf.hyp0) hi.wk
  exact (mul_eq_zero_of_left (eqb_of_ne ne)).eqSymm

theorem height_point_degree (N h i q : PTm n) (hh : Γ ⊢[PRAAx] lt h N)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] outerDegree (heightPoint N h i q) N ≐ q := by
  refine Prf.eqTrans ?_ (point_degree N h q hh)
  apply sum_congr_bounded degreeBody degreeBody
  ipra_enter [hj] with [hi] using [subst_heightPoint,subst_heightDegrees,subst_pointPowers]
  rw [degree_body_at,degree_body_at]
  exact (height_point_degree_at _ _ _ _ _ hi hj).eqTrans (point_powers_at _ _ _ _ hj).eqSymm

#print axioms height_point_at
#print axioms height_point_here
#print axioms height_point_degree_at
#print axioms height_point_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
