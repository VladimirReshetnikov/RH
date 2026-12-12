import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCyclicCharacter
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalMultiplesRange

/-! The cycle on the multiples of a divisor in the rank-one
cyclotomic trace has the same sampled values as the smaller full cycle.
Its integral trace contribution is the smaller modulus at the zero
frequency and zero elsewhere. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCycle

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterAdditiveCycleCancellation (additiveCycle identity_additive_cycle nonidentity_additive_cycle_bound)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision)
open RetainedCyclicCharacter (scaled_remainder)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero subst_naturalPoint)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P d k : PTm n) := pairT (pairT p P) (pairT d k)

def body : PTm 2 :=
  let p := fstT (fstT (var 1))
  let P := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  rootSample p P (rem (k*(d*var 0)) P)

def divisorCycle (p P F d k : PTm n) := sum body F (data p P d k)

def amount (F k : PTm n) := F*eqb (rem k F) zero

ipra_subst data
ipra_subst divisorCycle [GaussianRationalFiniteSum.subst_sum]
ipra_subst amount

private theorem root_congr {p P P' r r' : PTm n} (hP : Γ ⊢[PRAAx] P ≐ P')
    (hr : Γ ⊢[PRAAx] r ≐ r') : Γ ⊢[PRAAx] rootSample p P r ≐ rootSample p P' r' := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,hP,hr] using [subst_rootSample]

theorem row_at (p P d k i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data p P d k) ≐ rootSample p P (rem (k*(d*i)) P) := by
  let x := data p P d k
  have fields := fst_pair (Γ := Γ) (pairT p P) (pairT d k)
  have rows := snd_pair (Γ := Γ) (pairT p P) (pairT d k)
  have hp := (congrFst fields).eqTrans (fst_pair p P)
  have hP := (congrSnd fields).eqTrans (snd_pair p P)
  have hd := (congrFst rows).eqTrans (fst_pair d k)
  have hk := (congrSnd rows).eqTrans (snd_pair d k)
  change Γ ⊢[PRAAx] inst2 body i x ≐ _
  simp only [x,data,body,inst2,subst_rootSample,subst_fstT,subst_sndT,subst_ap2,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [hp,hP,congrAp2 remF (congrMul hk (congrMul hd (.eqRefl i))) hP] using [subst_rootSample]

/-- Read the original full-cycle row without changing its modulus. -/
theorem cycle_row_at (p F k i : PTm n) :
    Γ ⊢[PRAAx] inst2 CharacterAdditiveCycleCancellation.body i (CharacterAdditiveCycleCancellation.data p F k) ≐
      rootSample p F (rem (k*i) F) := by
  let x := CharacterAdditiveCycleCancellation.data p F k
  have hp : Γ ⊢[PRAAx] fstT x ≐ p := by ipra_pair_simp using [x,CharacterAdditiveCycleCancellation.data]
  have hP : Γ ⊢[PRAAx] fstT (sndT x) ≐ F := by ipra_pair_simp using [x,CharacterAdditiveCycleCancellation.data]
  have hk : Γ ⊢[PRAAx] sndT (sndT x) ≐ k := by ipra_pair_simp using [x,CharacterAdditiveCycleCancellation.data]
  change Γ ⊢[PRAAx] inst2 CharacterAdditiveCycleCancellation.body i x ≐ _
  simp only [CharacterAdditiveCycleCancellation.body,inst2,subst_rootSample,subst_fstT,subst_sndT,
    subst_ap2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [hp,hP,congrAp2 remF (congrMul hk (.eqRefl i)) hP] using [subst_rootSample]

theorem fitting_divisor (P d : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one d) (divides : Γ ⊢[PRAAx] rem P d ≐ zero) :
    let F := quo P d
    Γ ⊢[PRAAx] le one F ⋏ le F P ⋏ P ≐ d*F := by
  intro F
  have pos := Common.pos_of_one_le hd
  have size := (div_mod_at (x := P) pos).andE₁.eqTrans
    ((congrAdd (.eqRefl (d*F)) divides).eqTrans (add_zero (d*F)))
  have small := Division.quo_le_self (x := P) pos
  have nonzero : Γ ⊢[PRAAx] le one F := by
    refine .orE (zero_or_succ F) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have empty := size.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
    exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl _) empty hP.wk))
  exact .andI nonzero (.andI small size)

/-- Rescaling the modulus and argument together gives an exact
finite-sample identity, without taking a complex limit. -/
theorem readback (p P F d k : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hd : Γ ⊢[PRAAx] le one d) (size : Γ ⊢[PRAAx] P ≐ d*F) :
    Γ ⊢[PRAAx] divisorCycle p P F d k ≐ additiveCycle p F k := by
  unfold divisorCycle additiveCycle
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] with [hF,hd,size] using [subst_data,CharacterAdditiveCycleCancellation.subst_data,one]
  let S (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (S F) :: Γ.map Fm.shift
  have size' : Δ ⊢[PRAAx] S P ≐ S d*S F := size
  have addr : Δ ⊢[PRAAx] rem (S k*(S d*i)) (S P) ≐ S d*rem (S k*i) (S F) :=
    (congrAp2 remF (by ipra_ring : Δ ⊢[PRAAx] S k*(S d*i) ≐ S d*(S k*i))
      (size'.eqTrans (mul_comm _ _))).eqTrans (scaled_remainder (S F) (S d) (S k*i) hF hd)
  have phase : Δ ⊢[PRAAx] rootSample (S p) (S P) (rem (S k*(S d*i)) (S P)) ≐
      rootSample (S p) (S d*S F) (S d*rem (S k*i) (S F)) :=
    root_congr size' addr
  exact (row_at (S p) (S P) (S d) (S k) i).eqTrans (phase.eqTrans
    ((rootSample_scale_order (S p) (S F) (rem (S k*i) (S F)) (S d) hF hd).eqTrans
      (cycle_row_at (S p) (S F) (S k) i).eqSymm))

private theorem rotate (p P F d k : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (size : Γ ⊢[PRAAx] P ≐ d*F) :
    Γ ⊢[PRAAx] sum (shiftBody body) F (data p P d k) ≐ divisorCycle p P F d k := by
  let y := data p P d k
  let pos := Common.pos_of_one_le hP
  have congr : Γ ⊢[PRAAx] rem (k*(d*F)) P ≐ rem (k*(d*zero)) P := by
    have shape : Γ ⊢[PRAAx] k*(d*F) ≐ P*k+zero := by ipra_lc 𝔞 k * natEq size.eqSymm
    exact (congrAp2 remF shape (.eqRefl P)).eqTrans
      ((rem_add_mul pos k zero).eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl P)))
  have same : Γ ⊢[PRAAx] rootSample p P (rem (k*(d*F)) P) ≐ rootSample p P (rem (k*(d*zero)) P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,congr] using [subst_rootSample]
  have endpoints := (row_at p P d k F).eqTrans (same.eqTrans (row_at p P d k zero).eqSymm)
  have outputs := (GaussianRationalFiniteSum.sum_shift_first body F y).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_succ body F y).eqTrans
      ((qadd_congr (.eqRefl _) endpoints).eqTrans (qadd_commutative _ _)))
  exact (qadd_sub_cancel _ _ (GaussianRationalFiniteSum.sum_canonical (shiftBody body) F y)).eqSymm.eqTrans
    ((qsub_congr outputs (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (GaussianRationalFiniteSum.sum_canonical body F y)))

/-- A divisor mask in the original Fourier sum selects one complete
cycle. The positive representatives include the same endpoint phase
as the ordinary residue representatives. -/
theorem masked_cycle (p P d k : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one d) (divides : Γ ⊢[PRAAx] rem P d ≐ zero) :
    let f := CharacterAdditiveCycleCancellation.body
    let x := CharacterAdditiveCycleCancellation.data p P k
    let y := GaussianRationalMultiplesRange.data d P x
    Γ ⊢[PRAAx] sum (GaussianRationalMultiplesRange.maskedBody f) P y ≐ divisorCycle p P (quo P d) d k := by
  intro f x y
  let F := quo P d
  have size := (fitting_divisor P d hP hd divides).andE₂.andE₂
  refine (GaussianRationalMultiplesRange.sum_positive_multiples f d P x hd).eqTrans ?_
  refine Prf.eqTrans ?_ (rotate p P F d k hP size)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [F,rem,x,y,subst_data,GaussianRationalMultiplesRange.subst_data,
    CharacterAdditiveCycleCancellation.subst_data]
  let S (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let x := CharacterAdditiveCycleCancellation.data (S p) (S P) (S k)
  rw [inst2_shiftBody]
  exact (GaussianRationalMultiplesRange.multiples_body_at f (S d) (S P) x i).eqTrans
    ((cycle_row_at (S p) (S P) (S k) (S d*succ i)).eqTrans (row_at (S p) (S P) (S d) (S k) (succ i)).eqSymm)

/-- Every divisor contributes its ordinary integer cycle mass, with
a quantified error at the original common phase observation. -/
theorem comparison (p P F d k s : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d) (size : Γ ⊢[PRAAx] P ≐ d*F)
    (hs : Γ ⊢[PRAAx] le (separationPrecision F) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (divisorCycle p P F d k) (naturalPoint (amount F k))
      (F*cyclicProductBudget*separationDenominator F) (unit s) := by
  let r := rem k F
  let C := F*cyclicProductBudget*separationDenominator F
  have read := readback p P F d k hF hd size
  have den := unit_positive (Γ := Γ) s
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ := (r ≐ zero) :: Γ
    have hz : Δ ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have value := read.wk.eqTrans (identity_additive_cycle p F k hF.wk hz)
    have eq : Δ ⊢[PRAAx] amount F k ≐ F := by
      unfold amount
      exact (congrMul (.eqRefl _) (eqb_of_eq hz)).eqTrans (Common.mul_one_right F)
    have target : Δ ⊢[PRAAx] naturalPoint (amount F k) ≐ naturalPoint F := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [eq] using [subst_naturalPoint]
    exact distance_congr value.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same den.wk (zero_le C) (distance_refl_zero _ _ den.wk))
  · let Δ := (r ≐ succ (pred r)) :: Γ
    have nonzero : Δ ⊢[PRAAx] le one r := Order.zero_lt_of_eq_succ Prf.hyp0
    have notzero : Δ ⊢[PRAAx] neg (r ≐ zero) := .impI (lt_zero_absurd _ (le_congr (.eqRefl _) Prf.hyp0 nonzero.wk))
    have eq : Δ ⊢[PRAAx] amount F k ≐ zero := by
      unfold amount
      exact (congrMul (.eqRefl _) (eqb_of_ne notzero)).eqTrans (mul_zero F)
    have target : Δ ⊢[PRAAx] naturalPoint (amount F k) ≐ qzero := by
      refine Prf.eqTrans ?_ natural_point_zero
      ipra_congr (naturalPoint (var 0) : PTm 1) with [eq] using [subst_naturalPoint]
    have vanish := nonidentity_additive_cycle_bound p F k s hF.wk nonzero hs.wk hp.wk
    exact distance_congr read.wk.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ den.wk).iffMpr vanish)

#print axioms masked_cycle
#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCycle
