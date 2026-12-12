import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiObservationRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiTail
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! Uniform Cauchy estimates for the shifted Jacobi window at a fixed
positive rational coefficient. The truncations and both observation clocks
can advance independently above their computed floors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiObservationRate (rowBudget window_close)
open TerminalVacuumJacobiTail (cutoff_tail)
open TerminalVacuumJacobiWindow (body window)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def head (E : PTm n) := succ (succ ((num 36*C)*E))
def bits (E : PTm n) := binaryLength (head E*rowBudget*E)

theorem head_mono (E F : PTm n) (h : Γ ⊢[PRAAx] le E F) :
    Γ ⊢[PRAAx] le (head E) (head F) := by
  unfold head
  ipra_le 36*Groth.ι (Q.mk Γ (C))*sl h

/-- Cutting a paid window back to the common head has error at most one
reciprocal accuracy unit. -/
theorem head_tail (p q N c d K E : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (hE : Γ ⊢[PRAAx] le one E) (hK : Γ ⊢[PRAAx] le (head E) K)
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d K a b)
      (window p q N c d (head E) a b) one E := by
  let J := head E
  let L := monus K J
  have hJ : Γ ⊢[PRAAx] le two J := by
    unfold J head
    ipra_le!
  have hJ' : Γ ⊢[PRAAx] le ((num 36*C)*E) J :=
    le_trans (le_succ_self _) (le_succ_self _)
  have hc' := le_trans hd hc
  have cut : Γ ⊢[PRAAx] K ≐ J+L := eq_add_of_le hK
  have hour' : Γ ⊢[PRAAx] le (two*c*((J+L)*(J+L))) (unit q) := le_congr (congrMul (.eqRefl _) (congrMul cut cut)) (.eqRefl _) hour
  have tail := cutoff_tail p q N c d J L a b hN hc' hd hJ hour'
  have hScaled := Common.mul_le_mul hc hJ'
  have fits : Γ ⊢[PRAAx] le ((num 36*d*C)*E) (one*(c*J)) := by
    ipra_le sl hScaled
  exact distance_radius_mono _ _ _ _ _ _
    (Common.one_le_mul _ _ hc' (le_trans Common.one_le_two hJ)) hE fits
    (distance_congr (sum_index_congr body cut.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)

/-- Two independently extended literal windows differ by at most
3/E, uniformly in the torsion denominators and signed numerators. -/
theorem cofinal (p p' q q' N c d K K' E : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le d c)
    (hE : Γ ⊢[PRAAx] le one E)
    (hK : Γ ⊢[PRAAx] le (head E) K) (hK' : Γ ⊢[PRAAx] le (head E) K')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (bits E)) p)
    (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor (bits E)) p')
    (hq : Γ ⊢[PRAAx] le (bits E) q) (hq' : Γ ⊢[PRAAx] le (bits E) q')
    (hour : Γ ⊢[PRAAx] le (two*c*(K*K)) (unit q))
    (hour' : Γ ⊢[PRAAx] le (two*c*(K'*K')) (unit q')) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d K a b)
      (window p' q' N c d K' a b) (num 3) E := by
  let J := head E
  let t := bits E
  have first := head_tail p q N c d K E a b hN hd hc hE hK hour
  have final := head_tail p' q' N c d K' E a b hN hd hc hE hK' hour'
  have paid := (binary_length_correct (Γ := Γ) (J*rowBudget*E)).andE₁
  have middle := distance_radius_mono _ _ _ _ _ _
    (unit_positive t) hE (le_congr (.eqRefl _) (one_mul _).eqSymm paid)
    (window_close p p' q q' N c d J t a b hN hd hp hp' hq hq')
  have close := distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE first middle)
    (distance_symmetric _ _ _ _ hE final)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) close

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCofinal
