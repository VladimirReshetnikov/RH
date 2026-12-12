import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSnapshotWindow

/-! All three clocks of the actual CM Jacobi window can now vary
independently when the truncation advances. A common fixed head pays
the phase, Gaussian value, and Gaussian coefficient observations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFullCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head head_tail)
open TerminalVacuumJacobiObservationRate (window_close)
open TerminalVacuumJacobiSnapshotWindow (window_at_snapshots)
open TerminalVacuumJacobiWindow (window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (N d E : PTm n) :=
  let J := head E
  binaryLength ((J*TerminalVacuumJacobiObservationRate.rowBudget+
    J*TerminalVacuumJacobiSnapshotWindow.rowBudget N J d)*E)

def ready (p q r N d K E : PTm n) : Fm PTm n :=
  let t := clock N d E
  le (head E) K ⋏ le (phasePrecisionFloor t) p ⋏ le t q ⋏ le t r ⋏
    le (two*numerator d r*(K*K)) (unit q)

/-- The literal windows at actual CM coefficients are Cauchy uniformly
in the signed numerators. Their cutoffs and phase, value and coefficient
precision need not agree. -/
theorem cofinal (p p' q q' r s N d K K' E x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] ready p q r N d K E) (h' : Γ ⊢[PRAAx] ready p' q' s N d K' E) :
    Γ ⊢[PRAAx] distanceBounded
      (window p q N (numerator d r) (denominator r) K a b)
      (window p' q' N (numerator d s) (denominator s) K' a b) (num 3) E := by
  let J := head E
  let t := clock N d E
  let c := numerator d r
  let c' := numerator d s
  let e := denominator r
  let e' := denominator s
  have rc := coefficient_range d r hd
  have sc := coefficient_range d s hd
  have fit (v : PTm n) : Γ ⊢[PRAAx] le v (two*v) := by ipra_le!
  ipra_obtain ⟨hK,hp,hq,hr,hour⟩ := h
  ipra_obtain ⟨hK',hp',hq',hs,hour'⟩ := h'
  have first := head_tail p q N c e K E a b hN rc.andE₁
    (le_trans (fit e) rc.andE₂.andE₁) hE hK hour
  have final := head_tail p' q' N c' e' K' E a b hN sc.andE₁
    (le_trans (fit e') sc.andE₂.andE₁) hE hK' hour'
  have obs := window_close p p' q q' N c e J t a b hN rc.andE₁ hp hp' hq hq'
  have coeff := window_at_snapshots p' q' N d r s x J t a b hN hd hr hs hq'
  have core := distance_triangle_same _ _ _ _ _ _ (unit_positive t) obs coeff
  have paid := (binary_length_correct (Γ := Γ)
    ((J*TerminalVacuumJacobiObservationRate.rowBudget+J*TerminalVacuumJacobiSnapshotWindow.rowBudget N J d)*E)).andE₁
  have middle := distance_radius_mono _ _ _ _ _ _ (unit_positive t) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) core
  have close := distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE first middle)
    (distance_symmetric _ _ _ _ hE final)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) close

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFullCofinal
