import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseCutoffs
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Core.AlgebraTactics

/-! The literal wrapped phase used by the Jacobi lattice multiplier
gives a native name with independent external precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPhaseName

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_precision_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (regular exponent)
open GaussianNameArithmetic (recode_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical_unique)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (j P r : PTm n) := rootSample (phasePrecisionFloor j) P r
private def fromData (j x : PTm n) := sample j (fstT x) (sndT x)

ipra_subst sample [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
ipra_subst fromData

def rawF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)
def nameF : PR 2 := GaussianFastValueCut.nameF rawF
def data (P r : PTm n) := GaussianFastValueCut.nameData productBudget (pairT P r)
def snapshot (j : PTm n) := exponent productBudget j

ipra_subst data [productBudget]

private theorem raw_at (j P r : PTm n) :
    Γ ⊢[PRAAx] ap2 rawF j (pairT P r) ≐ sample j P r := by
  let x := pairT P r
  have read : Γ ⊢[PRAAx] ap2 rawF j x ≐ fromData j x := by
    simpa only [rawF,ap2,subst_fromData,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] sample j (fstT x) (sndT x) ≐ sample j P r
  ipra_congr (sample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl j,fst_pair P r,snd_pair P r] using [subst_sample]

private theorem ordered (P r j k : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le r P) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (sample j P r) (sample k P r)
      (productBudget*(unit j+unit k)) (unit j*unit k) := by
  have u := unit_positive (Γ := Γ) j
  have v := unit_positive (Γ := Γ) k
  have compare := rootSample_precision_distance (phasePrecisionFloor j) (phasePrecisionFloor k) P r j hP hr
    (le_refl _) (add_le_add_right _ hj)
  have charge : Γ ⊢[PRAAx] le (productBudget*(unit j*unit k)) ((productBudget*(unit j+unit k))*unit j) := by
    ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ u (Common.one_le_mul _ _ u v) charge (distance_symmetric _ _ _ _ u compare)

private theorem raw_regular (P r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] regular rawF productBudget (pairT P r) := by
  unfold regular
  ipra_enter with [hP,hr] using [productBudget]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let j : PTm (n+2) := var 1
  let k : PTm (n+2) := var 0
  let Δ := List.map (Fm.shift ∘ Fm.shift) Γ
  have close : Δ ⊢[PRAAx] distanceBounded (sample j (sh P) (sh r)) (sample k (sh P) (sh r))
      (productBudget*(unit j+unit k)) (unit j*unit k) := by
    refine .orE (le_total j k) (ordered _ _ j k hP.wk hr.wk Prf.hyp0) ?_
    have back := ordered (sh P) (sh r) k j hP.wk hr.wk Prf.hyp0
    exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (add_comm _ _)) (mul_comm _ _)
      (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive k) (unit_positive j)) back)
  exact distance_congr (raw_at j (sh P) (sh r)).eqSymm (raw_at k (sh P) (sh r)).eqSymm
    (.eqRefl _) (.eqRefl _) close

theorem point_name (P r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] pointCN nameF (data P r) :=
  GaussianFastValueCut.name_fast rawF _ _ (raw_regular P r hP hr)

theorem name_at (P r j : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF j (data P r) ≐ sample (snapshot j) P r := by
  let z := sample (snapshot j) P r
  have eq : Γ ⊢[PRAAx] GaussianFastValueCut.recode z ≐ z := canonical_unique _ _ _ _
    (GaussianFastValueCut.recode_canonical z) (rootSample_canonical _ _ _)
    (GaussianRationalL1.raw_den_positive z) (GaussianFastValueCut.recode_represents z) (GaussianRationalL1.raw_represents z)
  exact (GaussianFastValueCut.name_at rawF productBudget (pairT P r) j).eqTrans
    ((recode_congr (raw_at (snapshot j) P r)).eqTrans eq)

theorem against_name (p P r j k : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] le r P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P r) (ap2 nameF k (data P r)) productBudget (unit j) := by
  let q := phasePrecisionFloor (snapshot k)
  have hq : Γ ⊢[PRAAx] le (phasePrecisionFloor j) q := add_le_add_right _
    (le_trans hk (le_add_right _ _))
  have close : Γ ⊢[PRAAx] distanceBounded (rootSample p P r) (rootSample q P r) productBudget (unit j) :=
    .orE (le_total p q)
      (distance_symmetric _ _ _ _ (unit_positive j)
        (rootSample_precision_distance p q P r j hP.wk hr.wk hp.wk Prf.hyp0))
      (rootSample_precision_distance q p P r j hP.wk hr.wk hq.wk Prf.hyp0)
  have read : Γ ⊢[PRAAx] ap2 nameF k (data P r) ≐ rootSample q P r := name_at P r k
  exact distance_congr (.eqRefl (rootSample p P r)) read.eqSymm (.eqRefl productBudget) (.eqRefl (unit j)) close

#print axioms point_name
#print axioms against_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiPhaseName
