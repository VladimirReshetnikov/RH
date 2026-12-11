import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Core.BinderTactics

/-! A full cycle of the actual sampled additive roots cancels at each
nontrivial frequency, with an explicit finite error bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditiveCycleCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul rem_mul_congr2)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_canonical sum_shift_first multiplyBody multiply_body_at)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalReciprocal (qone subst_qone)
open GaussianRationalRiemannRefinement (termsDistance constantBody constant_sum)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel qmul_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterCycleCancellation (cancellation_of_rotation)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separation_denominator_positive separationPrecision root_sample_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P k : PTm n) : PTm n := pairT p (pairT P k)
ipra_subst data

def body : PTm 2 :=
  let t := var 1
  let P := fstT (sndT t)
  rootSample (fstT t) P (rem (sndT (sndT t)*var 0) P)

def additiveCycle (p P k : PTm n) : PTm n := sum body P (data p P k)

theorem row_at (p P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data p P k) ≐ rootSample p P (rem (k*i) P) := by
  have hx := snd_pair (Γ := Γ) p (pairT P k)
  simp only [body, data, inst2, subst_rootSample, subst_ap2, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p (pairT P k), hx.fstE, congrAp2 remF (congrMul hx.sndE (.eqRefl i)) hx.fstE]
    using [subst_rootSample]

private theorem full_shift (p P k : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    let x := data p P k
    Γ ⊢[PRAAx] sum (shiftBody body) P x ≐ sum body P x := by
  intro x
  have lhs : Γ ⊢[PRAAx] rem (k*P) P ≐ rem zero P := by
    ipra_rw [show Γ ⊢[PRAAx] k*P ≐ P*k+zero by ipra_ring, rem_add_mul hP k zero]
  have rhs : Γ ⊢[PRAAx] rem (k*zero) P ≐ rem zero P := by
    ipra_rw [mul_zero]
  have same : Γ ⊢[PRAAx] rootSample p P (rem (k*P) P) ≐ rootSample p P (rem (k*zero) P) := by
    ipra_rw [lhs.eqTrans rhs.eqSymm]
  have loop := (row_at p P k P).eqTrans (same.eqTrans (row_at p P k zero).eqSymm)
  have whole := (sum_shift_first body P x).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_succ body P x).eqTrans
      ((qadd_congr (.eqRefl _) loop).eqTrans (qadd_commutative _ _)))
  exact (qadd_sub_cancel _ _ (sum_canonical (shiftBody body) P x)).eqSymm.eqTrans
    ((qsub_congr whole (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical body P x)))

private theorem rotated_row (p P k i s : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    let x := data p P k
    let w := rootSample p P (rem k P)
    Γ ⊢[PRAAx] distanceBounded (inst2 (multiplyBody body) i (pairT w x))
      (inst2 (shiftBody body) i x) cyclicProductBudget (unit s) := by
  intro x w
  let r := rem k P
  let t := rem (k*i) P
  have pos := Common.pos_of_one_le hP
  have step : Γ ⊢[PRAAx] rem (k*succ i) P ≐ rem (r+t) P := by
    ipra_rw [show Γ ⊢[PRAAx] k*succ i ≐ k+k*i by ipra_ring]
    exact rem_add_congr pos (Division.rem_idempotent pos).eqSymm (Division.rem_idempotent pos).eqSymm
  have left := (multiply_body_at (Γ := Γ) body w i x).eqTrans
    (qmul_congr (.eqRefl w) (row_at p P k i))
  have right : Γ ⊢[PRAAx] inst2 (shiftBody body) i x ≐ rootSample p P (rem (r+t) P) := by
    rw [inst2_shiftBody]
    exact (row_at p P k (succ i)).eqTrans (by ipra_rw [step])
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p P r t s hP (div_mod_at (x := k) pos).andE₂ (div_mod_at (x := k*i) pos).andE₂ hp)

/-- The native full additive cycle at a nonzero frequency has norm at
most `P*cyclicProductBudget*separationDenominator(P)/2^s`. -/
theorem nonidentity_additive_cycle_bound (p P k s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one (rem k P))
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] bounded (additiveCycle p P k) (P*cyclicProductBudget*separationDenominator P) (unit s) := by
  let x := data p P k
  let w := rootSample p P (rem k P)
  have hpos := Common.pos_of_one_le hP
  have hB := separation_denominator_positive P hP
  have apart := root_sample_lower p P (rem k P) s hP hk (div_mod_at (x := k) hpos).andE₂ hs hp
  have errors : Γ ⊢[PRAAx] termsDistance (multiplyBody body) (shiftBody body) P (pairT w x) x
      cyclicProductBudget (unit s) := by
    ipra_enter [_live] with [hP, hp] using
      [termsDistance, w, x, subst_data, subst_rootSample, subst_pairT, subst_ap2, unit, pw, cyclicProductBudget,
       CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget, PTm.subst_num, phasePrecisionFloor]
    let sh (t : PTm n) := Syn.shift t
    exact rotated_row (sh p) (sh P) (sh k) (var 0) (sh s) hP hp
  exact cancellation_of_rotation body (shiftBody body) P x x w cyclicProductBudget (unit s) (separationDenominator P)
    (unit_positive s) hB (full_shift p P k hpos) apart errors

private theorem identity_row (p P k i : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] rem k P ≐ zero) : Γ ⊢[PRAAx] inst2 body i (data p P k) ≐ qone := by
  have pos := Common.pos_of_one_le hP
  have exp := (rem_mul_congr2 pos (hk.eqTrans (rem_zero P).eqSymm) (.eqRefl (rem i P))).eqTrans
    ((congrAp2 remF (zero_mul i) (.eqRefl P)).eqTrans (rem_zero P))
  exact (row_at p P k i).eqTrans
    ((by ipra_rw [exp] : Γ ⊢[PRAAx] rootSample p P (rem (k*i) P) ≐ rootSample p P zero).eqTrans
      (root_at_zero p P hP))

/-- At the zero frequency the additive-cycle mass is exactly the modulus. -/
theorem identity_additive_cycle (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] rem k P ≐ zero) : Γ ⊢[PRAAx] additiveCycle p P k ≐ naturalPoint P := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded body constantBody P (data p P k) qone ?_).eqTrans
    ((constant_sum qone P).eqTrans ((natScale_as_product P qone).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))))
  ipra_enter [_live] with [hP, hk] using [subst_data, subst_qone, subst_ap2]
  exact identity_row (Syn.shift p) (Syn.shift P) (Syn.shift k) (var 0) hP hk

#print axioms identity_additive_cycle
#print axioms nonidentity_additive_cycle_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterAdditiveCycleCancellation
