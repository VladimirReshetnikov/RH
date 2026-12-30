import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussBasis
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! # A fast name for the observed quadratic Gauss generator

The clock absorbs the number of summands and the uniform phase error.
The name returns the literal Gauss sum, so the finite square estimate
applies without recoding or an additional approximation error. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussName

open_ipra

open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (exponent query_budget subst_exponent)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded)
open TerminalVacuumQuadraticGaussBasis (radius gauss_bound later_distance)
open TwistThetaOrdinaryGaussRows (gaussSum subst_gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (d k : PTm n) := phasePrecisionFloor (exponent (d*productBudget) k)
def nameF : PR 2 := PTm.toPR (gaussSum (var 1) (precision (var 1) (var 0)) : PTm 2)

ipra_subst precision [subst_phasePrecisionFloor,subst_exponent,productBudget,pw]

theorem name_at (d k : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF k d ≐ gaussSum d (precision d k) := by
  simpa only [nameF,ap2,subst_gaussSum,subst_precision,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    (toPR_eq (Γ := Γ) (gaussSum (var 1) (precision (var 1) (var 0)) : PTm 2) ![k,d])

theorem le_precision (d k : PTm n) : Γ ⊢[PRAAx] le k (precision d k) :=
  le_trans (le_add_right k (GaussianFastValueCut.normalizer (d*productBudget))) (le_add_right _ _)

theorem name_bound (d k : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (ap2 nameF k d) (radius d) one :=
  GaussianRationalReciprocal.bound_congr (name_at d k).eqSymm (.eqRefl _) (.eqRefl _) (gauss_bound d _ hd)

/-- Compare the name with an independently sampled Gauss sum. -/
theorem against_name (d p j k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (gaussSum d p) (ap2 nameF k d) (d*productBudget) (unit j) := by
  let q := precision d k
  have hq : Γ ⊢[PRAAx] le (phasePrecisionFloor j) q := add_le_add_right _
    (le_trans hk (le_add_right _ _))
  refine distance_congr (.eqRefl _) (name_at d k).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact .orE (le_total p q)
    (distance_symmetric _ _ _ _ (unit_positive j) (later_distance d p q j hd.wk hp.wk Prf.hyp0))
    (later_distance d q p j hd.wk hq.wk Prf.hyp0)

private theorem ordered (d j k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF j d) (ap2 nameF k d)
      (unit j+unit k) (unit j*unit k) := by
  let L := d*productBudget
  let s := exponent L j
  have step := later_distance d (precision d j) (precision d k) s hd (le_refl _)
    (add_le_add_right _ (add_le_add_right _ hj))
  have fit : Γ ⊢[PRAAx] le (L*(unit j*unit k)) ((unit j+unit k)*unit s) :=
    le_congr (mul_assoc _ _ _) (mul_comm _ _)
      (Common.mul_le_mul (query_budget L j) (le_add_left (unit k) (unit j)))
  refine distance_congr (name_at d j).eqSymm (name_at d k).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s)
    (Common.one_le_mul _ _ (unit_positive j) (unit_positive k)) fit
    (distance_symmetric _ _ _ _ (unit_positive s) step)

theorem point_name (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] pointCN nameF d := by
  unfold pointCN
  ipra_enter with [hd]
  ipra_scope [j,k] sh Δ
  refine .orE (le_total j k) (ordered (sh d) j k hd.wk Prf.hyp0) ?_
  exact distance_congr (.eqRefl _) (.eqRefl _) (add_comm _ _) (mul_comm _ _)
    (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive k) (unit_positive j))
      (ordered (sh d) k j hd.wk Prf.hyp0))

#print axioms name_at
#print axioms le_precision
#print axioms name_bound
#print axioms against_name
#print axioms point_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussName
