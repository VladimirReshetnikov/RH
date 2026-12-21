import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeRational

/-! The chosen scalar conjugations use only the trailing
chain data. Identify the two ways of placing the coefficient
and group parameters in the scalar average. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (subst_survivors)
open SpreadDualVolume (subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadGramError (subst_inner)
open SpreadMatrixTrace (subst_tr)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalHorner (subst_qadd subst_qmul)
open GaussianRationalConjugation (subst_point)
open GaussianRationalMetric (subst_qsub)
open GaussianPositiveRealArithmetic (subst_positive)
open SpreadClassPairing (average average_at)
open SpreadClassMass (pick pick_at repack repack_at)
open SpreadSplit.Dilation (selector select_at subst_key)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarMean (Y : PTm 2) := average Y (pick (repack conjugate) selector)

def scalarArgs (G p N s y : PTm n) :=
  SpreadClassMass.args (pred p) (SpreadClassMass.args G (parameters p N s) y) y

ipra_subst scalarArgs

private theorem selected_index (p N s i j x d u G : PTm n) :
    let y := pairT d (input p N s u)
    let w := SpreadClassMass.args G (parameters p N s) y
    Γ ⊢[PRAAx] inst2 (pick (forLevel conjugate) selector) i (pairT j (pairT x y)) ≐
      inst2 (pick (repack conjugate) selector) i (pairT j (pairT w y)) := by
  intro y w
  have sel := (select_at (Γ := Γ) p N s d u x j).eqTrans (select_at p N s d u w j).eqSymm
  refine (pick_at _ _ _ _ _).eqTrans ((level_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((pick_at (repack conjugate) selector i j (pairT w y)).eqTrans (repack_at conjugate _ i G (parameters p N s) y y)).eqSymm
  exact congrInst2 conjugate (.eqRefl _) (congrPairT sel (.eqRefl _))

theorem selected_mean (Y : PTm 2) (p N s i x d u G : PTm n) :
    let y := pairT d (input p N s u)
    Γ ⊢[PRAAx] inst2 (average Y (pick (forLevel conjugate) selector)) i (SpreadClassMass.args (pred p) x y) ≐
      inst2 (scalarMean Y) i (scalarArgs G p N s y) := by
  intro y
  refine (average_at _ _ _ _ _).eqTrans
    (Prf.eqTrans (qmul_congr (.eqRefl _) ?_) (average_at _ _ _ _ _).eqSymm)
  unfold y
  ipra_qsum_congr [hj] using [SpreadClassMass.subst_args,subst_parameters,subst_input]
  refine (SpreadClassPairing.orbit_at _ _ _ _ _ _).eqTrans ?_
  exact (congrInst2 Y (selected_index _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (SpreadClassPairing.orbit_at _ _ _ _ _ _).eqSymm

#print axioms selected_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
