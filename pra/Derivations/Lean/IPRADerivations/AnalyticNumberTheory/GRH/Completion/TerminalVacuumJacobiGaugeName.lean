import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSnapshot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeValueName
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! The literal damping and rotation gauge is a native Gaussian point
name. The checked comparison pays independent phase, Gaussian and CM
coefficient observations against that name. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeName

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (regular exponent)
open GaussianNameArithmetic (recode_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (qmul_canonical canonical_unique)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeSamples (gauge subst_gauge)
open TerminalVacuumJacobiGaugeSnapshot (sampleBudget subst_sampleBudget gauge_close)
open TerminalVacuumJacobiGaugeValueName (data subst_data)
open TerminalVacuumJacobiSnapshotWindow (subst_numerator subst_denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def budget (d H : PTm n) := sampleBudget (num 4*(H*H)) d

def observation (N d H j : PTm n) (a b : ZT n) :=
  gauge (phasePrecisionFloor j) j N (numerator d j) (denominator j) H a b

ipra_subst budget
ipra_subst observation [subst_phasePrecisionFloor]

private def fromData (j x : PTm n) :=
  let ndh := fstT x
  let nd := fstT ndh
  let a := fstT (sndT x)
  let b := sndT (sndT x)
  observation (fstT nd) (sndT nd) (sndT ndh) j ⟨fstT a,sndT a⟩ ⟨fstT b,sndT b⟩

ipra_subst fromData [ZT.subst]

def rawF : PR 2 := PTm.toPR (fromData (var 0) (var 1) : PTm 2)

private theorem raw_at (j N d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ap2 rawF j (data N d H a b) ≐ observation N d H j a b := by
  let x := data N d H a b
  have read : Γ ⊢[PRAAx] ap2 rawF j x ≐ fromData j x := by
    simpa only [rawF,ap2,subst_fromData,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      (toPR_eq (Γ := Γ) (fromData (var 0) (var 1) : PTm 2) ![j,x])
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx] observation (fstT (fstT (fstT x))) (sndT (fstT (fstT x))) (sndT (fstT x)) j
    ⟨fstT (fstT (sndT x)),sndT (fstT (sndT x))⟩ ⟨fstT (sndT (sndT x)),sndT (sndT (sndT x))⟩ ≐ _
  ipra_congr (observation (var 0) (var 1) (var 2) (var 3) ⟨var 4,var 5⟩ ⟨var 6,var 7⟩ : PTm 8)
    with [(by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),.eqRefl _,
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data]),
      (by ipra_pair_simp using [x,data]),(by ipra_pair_simp using [x,data])] using [subst_observation,ZT.subst]

def nameF : PR 2 := GaussianFastValueCut.nameF rawF
def nameData (N d H : PTm n) (a b : ZT n) :=
  GaussianFastValueCut.nameData (budget d H) (data N d H a b)
def snapshot (d H j : PTm n) := exponent (budget d H) j

ipra_subst nameData
ipra_subst snapshot

private theorem ordered (N d H r s : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (observation N d H r a b) (observation N d H s a b)
      (budget d H*(unit r+unit s)) (unit r*unit s) := by
  let U := unit r
  let V := unit s
  let C := budget d H
  have hU := unit_positive (Γ := Γ) r
  have hV := unit_positive (Γ := Γ) s
  have close := gauge_close (phasePrecisionFloor r) (phasePrecisionFloor s) r s N d r s H zero r a b hN hd
    (le_refl r) h (le_refl r) h (le_refl _) (add_le_add_right _ h)
  have fit : Γ ⊢[PRAAx] le (C*(U*V)) ((C*(U+V))*U) := by ipra_le!
  exact distance_radius_mono _ _ _ _ _ _ hU (Common.one_le_mul _ _ hU hV) fit close

private theorem raw_regular (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] regular rawF (budget d H) (data N d H a b) := by
  unfold regular
  ipra_enter with [hN,hd] using [subst_budget,subst_data]
  let sh := fun (t : PTm n) => Syn.shift (Syn.shift t)
  let w := fun (z : ZT n) => (z.subst (fun i => var i.succ)).subst (fun i => var i.succ)
  let r : PTm (n+2) := var 1
  let s : PTm (n+2) := var 0
  let Δ := List.map (Fm.shift ∘ Fm.shift) Γ
  have pair : Δ ⊢[PRAAx] distanceBounded (observation (sh N) (sh d) (sh H) r (w a) (w b))
      (observation (sh N) (sh d) (sh H) s (w a) (w b)) (budget (sh d) (sh H)*(unit r+unit s)) (unit r*unit s) := by
    refine .orE (le_total r s) (ordered _ _ _ r s _ _ hN.wk hd.wk Prf.hyp0) ?_
    have reverse := ordered (sh N) (sh d) (sh H) s r (w a) (w b) hN.wk hd.wk Prf.hyp0
    exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (add_comm _ _)) (mul_comm _ _)
      (distance_symmetric _ _ _ _ (Common.one_le_mul _ _ (unit_positive s) (unit_positive r)) reverse)
  exact distance_congr (raw_at r (sh N) (sh d) (sh H) (w a) (w b)).eqSymm
    (raw_at s (sh N) (sh d) (sh H) (w a) (w b)).eqSymm (.eqRefl _) (.eqRefl _) pair

theorem point_name (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN nameF (nameData N d H a b) :=
  GaussianFastValueCut.name_fast rawF _ _ (raw_regular N d H a b hN hd)

/-- The actual Gaussian gauge name observation reads its original
rational damping factor and wrapped phase at the selected snapshot. -/
theorem name_at (j N d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ap2 nameF j (nameData N d H a b) ≐ observation N d H (snapshot d H j) a b := by
  let Z := observation N d H (snapshot d H j) a b
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical Z := qmul_canonical _ _
  have eq : Γ ⊢[PRAAx] GaussianFastValueCut.recode Z ≐ Z :=
    canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical Z) can
      (GaussianRationalL1.raw_den_positive Z) (GaussianFastValueCut.recode_represents Z) (GaussianRationalL1.raw_represents Z)
  exact (GaussianFastValueCut.name_at rawF (budget d H) (data N d H a b) j).eqTrans
    ((recode_congr (raw_at (snapshot d H j) N d H a b)).eqTrans eq)

theorem against_name (p q r N d H t j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le t r) (hq : Γ ⊢[PRAAx] le t q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hj : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (gauge p q N (numerator d r) (denominator r) H a b)
      (ap2 nameF j (nameData N d H a b)) (budget d H) (unit t) := by
  let s := snapshot d H j
  have hs : Γ ⊢[PRAAx] le t s := le_trans hj (le_add_right _ _)
  exact distance_congr (.eqRefl _) (name_at j N d H a b).eqSymm (.eqRefl _) (.eqRefl _)
    (gauge_close p (phasePrecisionFloor s) q s N d r s H zero t a b hN hd hr hs hq hs hp (add_le_add_right _ hs))

#print axioms point_name
#print axioms name_at
#print axioms against_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeName
