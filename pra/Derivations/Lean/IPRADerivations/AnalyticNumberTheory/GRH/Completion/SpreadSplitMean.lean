import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCounting

/-! Moving the split group parameters into the level input leaves
each term of the class average unchanged. The energy therefore
uses the same correlation bound as the standalone group. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (column_entry)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassPairing (average average_at orbit_at meanEnergy)
open SpreadClassMass (matchesAt inner_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem average_level (Y : PTm 2) (p N s i G x d u : PTm n) :
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] inst2 (average Y (forLevel conjugate)) i (pairT G (pairT x y)) ≐
      inst2 (average Y conjugate) i (pairT G (pairT (parameters p N s) y)) := by
  intro y
  refine (average_at _ _ _ _ _).eqTrans
    (Prf.eqTrans (qmul_congr (.eqRefl _) ?_) (average_at _ _ _ _ _).eqSymm)
  unfold y
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hg] using [subst_parameters,subst_input]
  rw [← GaussianRationalFubini.column_body_at,← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((orbit_at _ _ _ _ _ _).eqTrans ?_)
  exact (congrInst2 _ (level_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((column_entry _ _ _ _).eqTrans (orbit_at _ _ _ _ _ _)).eqSymm

theorem energy_level (Y : PTm 2) (p N s G x d u : PTm n) :
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] meanEnergy Y (forLevel conjugate) G G x y ≐
      meanEnergy Y conjugate G G (parameters p N s) y := by
  intro y
  have h : Γ ⊢[PRAAx] matchesAt (average Y (forLevel conjugate)) (average Y conjugate)
      G (pairT G (pairT x y)) (pairT G (pairT (parameters p N s) y)) := by
    unfold matchesAt y
    ipra_enter [_hi] using [subst_input,subst_parameters]
    exact average_level _ _ _ _ _ _ _ _ _
  exact inner_eq _ _ _ _ _ _ _ _ _ h h

#print axioms average_level
#print axioms energy_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
