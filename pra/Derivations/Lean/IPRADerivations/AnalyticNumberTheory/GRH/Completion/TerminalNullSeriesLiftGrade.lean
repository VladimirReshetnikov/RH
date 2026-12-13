import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPrice

/-! The grade of the pairing equals p^e times the source variable
grade plus the partner variable grade. The same formula includes
the row charges at the two sites. -/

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
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
open TerminalNullChoice (neighborCharge subst_neighborCharge)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_charge_at (N h i q u v b j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 sourceChargeBody j (sourceChargeData (heightPoint N h i q) u v b) ≐
      eqb h j * (q * neighborCharge u v b (succ h)) := by
  refine (source_charge_body_at _ _ _ _ _).eqTrans ?_
  have e := (height_degree_at (heightPoint N h i q) N j hj).eqSymm.eqTrans
    (height_point_degree_at N h i q j hi hj)
  refine (congrMul e (.eqRefl _)).eqTrans ((mul_assoc _ _ _).eqTrans ?_)
  ipra_cases (eq_or_ne h j) as [eq,ne]
  · ipra_rw [eq] using [subst_neighborCharge]
  ipra_rw [eqb_of_ne ne,zero_mul,zero_mul]

theorem point_charge_sum (N h i q u v b : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] ap2 (sumF sourceChargeBody) N (sourceChargeData (heightPoint N h i q) u v b) ≐
      q * neighborCharge u v b (succ h) := by
  apply sum_point _ _ _ _ _ hh
  ipra_enter [hj] with [hi] using [subst_sourceChargeData,subst_heightPoint,subst_neighborCharge]
  exact point_charge_at _ _ _ _ _ _ _ _ hi hj

def directionGrade (p F S m J N U M K A B E r s t h i b D I : PTm n) :=
  I * sourceRowCost p F S m J N U M K A B E r s h i +
    (pw p J*D) * neighborCharge (entry M s) (entry M t) b (succ h)
ipra_subst directionGrade

theorem height_point_grade (p F S m J N U M K A B E r s t h i g j b D I q : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] outerGrade p F S m J N U M K A B E r s t (succ g) (heightPoint N h i q) j b D I ≐
      q * directionGrade p F S m J N U M K A B E r s t h i b D I +
        directionGrade p F S m J N U M K A B E r t s g j b D I := by
  dsimp only [outerGrade,outerNeighborCost,outerFrameCost]
  ipra_rw [source_row_sum p F S m J N U M K A B E r s t h i b q hh hi,
    point_charge_sum N h i q (entry M s) (entry M t) b hh hi]
  unfold directionGrade
  change Γ ⊢[PRAAx] I * (q * sourceRowCost p F S m J N U M K A B E r s h i +
    sourceRowCost p F S m J N U M K A B E r t g j) + _ ≐ _
  ipra_ring

#print axioms point_charge_at
#print axioms point_charge_sum
#print axioms height_point_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
