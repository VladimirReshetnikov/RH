import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-! Exact finite Gaussian norm estimates for the growing and decaying
dyadic sequences in the two-radius polynomial propagation step. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_bound (A D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded qzero A D :=
  (GaussianReconstructionRoots.distance_zero_iff qzero A D hd).iffMp
    (distance_radius_mono_same hd (zero_le A) (distance_refl_zero qzero D hd))

def growingRows (f : PTm 2) (N x p : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (unit (var 0)) (unit (Syn.shift p)))
ipra_subst growingRows [Syn.shift_subst,Syn.subst_shift]

private theorem growing_at (f : PTm 2) (N x p i : PTm n) (h : Γ ⊢[PRAAx] growingRows f N x p)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (inst2 f i x) (unit i) (unit p) := by
  apply Prf.impE _ hi
  simpa only [growingRows,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,subst_unit,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

/-- Arbitrary actual finite rows bounded by 2^j/2^p sum to at most
2^N/2^p, uniformly in the original finite prefix. -/
theorem growing_sum (f : PTm 2) (N x p : PTm n) (h : Γ ⊢[PRAAx] growingRows f N x p) :
    Γ ⊢[PRAAx] bounded (sum f N x) (unit N) (unit p) := by
  let I : Fm PTm (n+1) := bounded (sum f (var 0) (Syn.shift x)) (unit (var 0)) (unit (Syn.shift p))
  ipra_qfind_upto N with I (le_QF _ _) [I,subst_bounded,subst_sum,subst_unit]
  · exact bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bound (unit zero) (unit p) (unit_positive p))
  · let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let P := Syn.shift p
    let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
    have rows : Δ ⊢[PRAAx] growingRows f (Syn.shift N) X P := by
      simpa only [Δ,X,P,Fm.shift,Syn.shift,subst_growingRows] using h.shift.wk2
    have old : Δ ⊢[PRAAx] bounded (sum f i X) (unit i) (unit P) := Prf.hyp1
    have cur := growing_at f (Syn.shift N) X P i rows Prf.hyp0
    have pay : Δ ⊢[PRAAx] unit i+unit i ≐ unit (succ i) :=
      (show Δ ⊢[PRAAx] unit i+unit i ≐ unit i*two by ipra_ring).eqTrans (pw_succ two i).eqSymm
    exact bound_congr (GaussianRationalFiniteSum.sum_succ f i X).eqSymm pay (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ (unit_positive P) old cur)

def decayingRows (f : PTm 2) (N x A D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift D*unit (var 0)))
ipra_subst decayingRows [Syn.shift_subst,Syn.subst_shift]

private theorem decaying_at (f : PTm 2) (N x A D i : PTm n) (h : Γ ⊢[PRAAx] decayingRows f N x A D)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (inst2 f i x) A (D*unit i) := by
  apply Prf.impE _ hi
  simpa only [decayingRows,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,PTm.subst_mul,subst_unit,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private theorem decaying_step (f : PTm 2) (m x A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (sum f m x) (two*A*pred (unit m)) (D*unit m))
    (hterm : Γ ⊢[PRAAx] bounded (inst2 f m x) A (D*unit m)) :
    Γ ⊢[PRAAx] bounded (sum f (succ m) x) (two*A*pred (unit (succ m))) (D*unit (succ m)) := by
  let E := unit m
  let Y := unit (succ m)
  have e : Γ ⊢[PRAAx] Y ≐ E*two := pw_succ two m
  have hp : Γ ⊢[PRAAx] E ≐ succ (pred E) := Common.pos_of_one_le (unit_positive m)
  have next : Γ ⊢[PRAAx] pred Y ≐ two*pred E+one :=
    (congrPred (e.eqTrans ((congrMul hp (.eqRefl _)).eqTrans (by ipra_ring)))).eqTrans (pred_succ _)
  have hOld : Γ ⊢[PRAAx] le one (D*E) := positive_product _ _ hD (unit_positive m)
  have hNew : Γ ⊢[PRAAx] le one (D*Y) := positive_product _ _ hD (unit_positive (succ m))
  have before := bounded_sum_same _ _ _ _ _ hOld h hterm
  have pay : Γ ⊢[PRAAx] le ((two*A*pred E+A)*(D*Y)) ((two*A*pred Y)*(D*E)) := by
    have lhs := congrMul (.eqRefl (two*A*pred E+A)) (congrMul (.eqRefl D) e)
    have rhs := congrMul (congrMul (.eqRefl (two*A)) next) (.eqRefl (D*E))
    have align : Γ ⊢[PRAAx] (two*A*pred E+A)*(D*(E*two)) ≐ (two*A*(two*pred E+one))*(D*E) := by ipra_ring
    exact le_congr (lhs.eqTrans align).eqSymm rhs.eqSymm (le_refl _)
  exact bound_congr (GaussianRationalFiniteSum.sum_succ f m x).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hOld hNew pay before)

/-- Arbitrary finite Gaussian rows bounded by A/(D·2^j) have norm
at most 2A/D. The constant is independent of the truncation length. -/
theorem decaying_sum (f : PTm 2) (N x A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] decayingRows f N x A D) :
    Γ ⊢[PRAAx] bounded (sum f N x) (two*A) D := by
  have finite : Γ ⊢[PRAAx] bounded (sum f N x) (two*A*pred (unit N)) (D*unit N) := by
    let I : Fm PTm (n+1) := bounded (sum f (var 0) (Syn.shift x))
      (two*Syn.shift A*pred (unit (var 0))) (Syn.shift D*unit (var 0))
    ipra_qfind_upto N with I (le_QF _ _) [I,subst_bounded,subst_sum,subst_unit]
    · exact bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _)
        (zero_bound (two*A*pred (unit zero)) (D*unit zero) (positive_product _ _ hD (unit_positive zero)))
    · let i : PTm (n+1) := var 0
      let X := Syn.shift x
      let R := Syn.shift A
      let B := Syn.shift D
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      have rows : Δ ⊢[PRAAx] decayingRows f (Syn.shift N) X R B := by
        simpa only [Δ,X,R,B,Fm.shift,Syn.shift,subst_decayingRows] using h.shift.wk2
      have hd : Δ ⊢[PRAAx] le one B := by
        simpa only [Δ,B,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero,one] using hD.shift.wk2
      have cur := decaying_at f (Syn.shift N) X R B i rows Prf.hyp0
      exact decaying_step f i X R B hd Prf.hyp1 cur
  have predBound : Γ ⊢[PRAAx] le (pred (unit N)) (unit N) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive N)).eqSymm (le_succ_self _)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (unit_positive N)) hD
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*A*D) predBound))
    finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusSum
