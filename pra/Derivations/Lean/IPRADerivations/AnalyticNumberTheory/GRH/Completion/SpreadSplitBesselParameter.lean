import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhase

/-! Keep the matrix input separate from the normalized
chain data. Conjugation depends only on the split group
and therefore ignores this extra parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (column_entry)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (average average_at orbit_at meanEnergy)
open SpreadClassMass (matchesAt inner_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def front (Y : PTm 2) : PTm 2 := inst2 Y (var 0) (fstT (var 1))

theorem front_at (Y : PTm 2) (i y u : PTm n) :
    Γ ⊢[PRAAx] inst2 (front Y) i (pairT y u) ≐ inst2 Y i y := by
  ipra_eval [front]
  exact congrInst2 Y (.eqRefl _) (fst_pair _ _)

private theorem perm_at (p N s g i y u : PTm n) :
    Γ ⊢[PRAAx] inst2 conjugate i (pairT g (pairT (parameters p N s) (pairT y u))) ≐
      inst2 conjugate i (pairT g (pairT (parameters p N s) y)) := by
  exact (run _ _ _ _ _ _ _ _ (conjugate_program p N s g (pairT y u))).eqTrans
    (run _ _ _ _ _ _ _ _ (conjugate_program p N s g y)).eqSymm

theorem average_front (Y : PTm 2) (p N s i G y u : PTm n) :
    let x := parameters p N s
    Γ ⊢[PRAAx] inst2 (average (front Y) conjugate) i (pairT G (pairT x (pairT y u))) ≐
      inst2 (average Y conjugate) i (pairT G (pairT x y)) := by
  intro x
  refine (average_at _ _ _ _ _).eqTrans
    (Prf.eqTrans (qmul_congr (.eqRefl _) ?_) (average_at _ _ _ _ _).eqSymm)
  unfold x
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hg] using [subst_parameters]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((SpreadClassPairing.orbit_at _ _ _ _ _ _).eqTrans ?_)
  refine (front_at _ _ _ _).eqTrans ?_
  exact (congrInst2 _ (perm_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((column_entry _ _ _ _).eqTrans (SpreadClassPairing.orbit_at _ _ _ _ _ _)).eqSymm

theorem energy_front (Y : PTm 2) (p N s G y u : PTm n) :
    let x := parameters p N s
    Γ ⊢[PRAAx] meanEnergy (front Y) conjugate G G x (pairT y u) ≐ meanEnergy Y conjugate G G x y := by
  intro x
  have h : Γ ⊢[PRAAx] matchesAt (average (front Y) conjugate) (average Y conjugate)
      G (pairT G (pairT x (pairT y u))) (pairT G (pairT x y)) := by
    unfold matchesAt x
    ipra_enter [_hi] using [subst_parameters]
    exact average_front _ _ _ _ _ _ _ _
  exact inner_eq _ _ _ _ _ _ _ _ _ h h

#print axioms average_front
#print axioms energy_front

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
