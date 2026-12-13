import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeTransition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSnapshotWindow
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! The scalar relating nested damping bands is a native exponential
name, with independent CM and Gaussian observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiTransitionName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianEulerDecayMesh (observation)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFastValueCut (regular exponent)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (recode_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (canonical_unique)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeSnapshot (decay_close)
open TerminalVacuumJacobiGaugeTransition (radialGap transition)
open TerminalVacuumJacobiSnapshotWindow (subst_numerator subst_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominatorBase (N : PTm n) := (two*N)*(two*N)
def budget (d S : PTm n) := num 16*(d+num 4)*S+num 16
def sample (j R S d : PTm n) := observation (numerator d j*S) (denominator j*R) j

private def rawData (R S d : PTm n) := pairT R (pairT S d)
private def fromData (j x : PTm n) := sample j (fstT x) (fstT (sndT x)) (sndT (sndT x))

ipra_subst denominatorBase
ipra_subst budget
ipra_subst sample [subst_numerator,subst_denominator]
ipra_subst rawData
ipra_subst fromData

def rawF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)

private theorem raw_at (j R S d : PTm n) :
    Γ ⊢[PRAAx] ap2 rawF j (rawData R S d) ≐ sample j R S d := by
  let x := rawData R S d
  have read : Γ ⊢[PRAAx] ap2 rawF j x ≐ fromData j x := by
    simpa only [rawF,ap2,subst_fromData,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] sample j (fstT x) (fstT (sndT x)) (sndT (sndT x)) ≐ sample j R S d
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl _,(by ipra_pair_simp using [x,rawData]),(by ipra_pair_simp using [x,rawData]),
      (by ipra_pair_simp using [x,rawData])] using [subst_sample]

def nameF : PR 2 := GaussianFastValueCut.nameF rawF
def radialData (R S d : PTm n) := GaussianFastValueCut.nameData (budget d S) (rawData R S d)
def radialClock (d S j : PTm n) := exponent (budget d S) j

def nameData (N d H J : PTm n) := radialData (denominatorBase N) (radialGap H J) d
def snapshot (d H J j : PTm n) := radialClock d (radialGap H J) j

ipra_subst radialData
ipra_subst radialClock
ipra_subst nameData
ipra_subst snapshot

private theorem base_positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (denominatorBase N) := by
  have h := Common.one_le_mul _ _ Common.one_le_two hN
  exact Common.one_le_mul _ _ h h

private theorem ordered (R S d j k : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (sample j R S d) (sample k R S d)
      (budget d S*(unit j+unit k)) (unit j*unit k) := by
  have hU := unit_positive (Γ := Γ) j
  have hV := unit_positive (Γ := Γ) k
  have rate := decay_close j k R S S d j k j hR hd (le_refl S) (le_refl j) hj (le_refl j) hj
  have fit : Γ ⊢[PRAAx] le (budget d S*(unit j*unit k)) ((budget d S*(unit j+unit k))*unit j) := by ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ hU (Common.one_le_mul _ _ hU hV) fit rate

private theorem raw_regular (R S d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] regular rawF (budget d S) (rawData R S d) := by
  unfold regular
  ipra_enter with [hR,hd] using [subst_budget,subst_rawData]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let j : PTm (n+2) := var 1
  let k : PTm (n+2) := var 0
  let Δ := List.map (Fm.shift ∘ Fm.shift) Γ
  have pair : Δ ⊢[PRAAx] distanceBounded (sample j (sh R) (sh S) (sh d)) (sample k (sh R) (sh S) (sh d))
      (budget (sh d) (sh S)*(unit j+unit k)) (unit j*unit k) := by
    refine .orE (le_total j k) (ordered _ _ _ j k hR.wk hd.wk Prf.hyp0) ?_
    have reverse := ordered (sh R) (sh S) (sh d) k j hR.wk hd.wk Prf.hyp0
    exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (add_comm _ _)) (mul_comm _ _)
      (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive k) (unit_positive j)) reverse)
  exact distance_congr (raw_at j (sh R) (sh S) (sh d)).eqSymm (raw_at k (sh R) (sh S) (sh d)).eqSymm
    (.eqRefl _) (.eqRefl _) pair

/-- A nonnegative radial rational times the native CM coefficient
gives a convergent Gaussian name with an explicit precision schedule. -/
theorem radial_name (R S d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (radialData R S d) :=
  GaussianFastValueCut.name_fast rawF _ _ (raw_regular R S d hR hd)

theorem point_name (N d H J : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (nameData N d H J) :=
  radial_name _ _ _ (base_positive N hN) hd

private theorem sample_canonical (v R S d : PTm n) : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (sample v R S d) :=
  GaussianRadiusExponentialName.sample_canonical constantF _ v (decayPoint _ _)

theorem radial_at (R S d j : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF j (radialData R S d) ≐ sample (radialClock d S j) R S d := by
  let v := radialClock d S j
  let T := sample v R S d
  have eq : Γ ⊢[PRAAx] GaussianFastValueCut.recode T ≐ T :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical T) (sample_canonical _ _ _ _)
      (GaussianRationalL1.raw_den_positive T) (GaussianFastValueCut.recode_represents T) (GaussianRationalL1.raw_represents T)
  exact (GaussianFastValueCut.name_at rawF (budget d S) (rawData R S d) j).eqTrans
    ((recode_congr (raw_at v R S d)).eqTrans eq)

theorem name_at (N d H J j : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF j (nameData N d H J) ≐
      transition (snapshot d H J j) N (numerator d (snapshot d H J j)) (denominator (snapshot d H J j)) H J :=
  radial_at (denominatorBase N) (radialGap H J) d j

theorem against_radial_name (q r R S d j k : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le j r) (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded
      (observation (numerator d r*S) (denominator r*R) q)
      (ap2 nameF k (radialData R S d)) (budget d S) (unit j) := by
  let v := radialClock d S k
  have hv : Γ ⊢[PRAAx] le j v := le_trans hk (le_add_right _ _)
  have rate := decay_close q v R S S d r v j hR hd (le_refl S) hr hv hq hv
  exact distance_congr (.eqRefl _) (radial_at R S d k).eqSymm (.eqRefl _) (.eqRefl _) rate

theorem against_name (q r N d H J j k : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le j r) (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded
      (transition q N (numerator d r) (denominator r) H J)
      (ap2 nameF k (nameData N d H J)) (budget d (radialGap H J)) (unit j) :=
  against_radial_name q r (denominatorBase N) (radialGap H J) d j k (base_positive N hN) hd hr hq hk

#print axioms radial_name
#print axioms against_radial_name
#print axioms point_name
#print axioms name_at
#print axioms against_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiTransitionName
