import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostPath
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Core.Search
import IPRADerivations.Core.CongruenceTactic

/-!
# The last stage of a real path to the right of a point, and the size of one step

## The reference argument

`Lib/Analytic/Landau.lean`, lines 237–256 (`IsPolar.landau`): `a` is the least upper bound of the
real points where the transform does not converge; the sign of the residue is tested at real points
`x > a` near `a` (lines 194–199). In the finite argument the path of centres is discrete, so the
test point is the LAST centre that is still at distance at least `e/F` to the right of the root
`ρ`, and its distance to `ρ` is less than `e/F` plus one step.

## The search

`ctr : PTm 2` is a path of centres in the variables `(stage, datum)`, `ρ` a Gaussian rational,
`e/F` a gap. With `BoxRightmostGap.gapAbove c e F` (`c ≥ e/F` for a rational code `c`):

* `gapBit c e F`: the bit of `gapAbove c e F` (`bit_of_gap`, `gap_of_bit`, `no_gap_of_bit`);
* `lastStage ctr N x ρ e F`: the least `i < N` such that the stage `i + 1` FAILS
  `re (ctr(i+1,x) − ρ) ≥ e/F`, and `N` if there is none (`Core/Search`, `Search.mu`);
* `last_stage_bound`: `lastStage ≤ N`;
* `last_stage_before`: every stage `j + 1` with `j < lastStage` has the gap;
* `last_stage_gap`: if the stage `0` has the gap, the stage `lastStage` has the gap;
* `last_stage_next`: if `lastStage < N`, the stage `lastStage + 1` fails the gap;
* `last_stage_passed`: if some stage `i + 1`, `i < N`, fails the gap, then `lastStage < N`.

No monotonicity of the path is used: `lastStage` is the first stage whose successor fails.

## The step of the stage path of the continuation

For the centres `c(t,x) = a_t/b + r0`, `a_t = j_k·2v′ ∸ t·u·w`, `b = w·2v′`
(`ModelJoinPath.joinCentre`):

* `monus_step`: `M ∸ t·q ≤ (M ∸ (t+1)·q) + q`;
* `centre_gap_upper`: `a ≤ a′ + sn` gives `re (a/b + r − ρ) ≤ re (a′/b + r − ρ) + sn/b`
  (`RationalValueBounds.upper`);
* `join_gap_upper`: `re (c(t,x) − ρ) ≤ re (c(t+1,x) − ρ) + (u·w)/(w·2v′)`: one stage moves the
  centre to the left by at most `u/(2v′)`. No room hypothesis is needed (a truncated numerator
  moves less).

Hypotheses: `1 ≤ b` in `centre_gap_upper`; `1 ≤ w`, `1 ≤ v′` in `join_gap_upper`; `start` (the gap
at the stage `0`) in `last_stage_gap`; `lastStage < N` in `last_stage_next`. Not proved here: that
the stage `0` has the gap and that the path passes the point before the stage `N`; nothing about
root lists.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreStage

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_congr)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleFamily (kernel_numerator_at)
open ChartDictionaryAffine (stageCentre)
open ChartDictionaryStages (familyNumerator familyDenominator)
open ModelJoinPath (joinCentre join_centre_at)
open BoxRightmostGap (gapAbove real_difference)
open BoxRightmostPath (centre_real family_denominator_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The bit of a gap -/

/-- The bit of `c ≥ e/F` (`BoxRightmostGap.gapAbove c e F`). -/
def gapBit (c e F : PTm n) : PTm n :=
  eqb (monus (e * denominatorOf c + F * (numeratorOf c).neg) (F * (numeratorOf c).pos)) zero

ipra_subst gapBit [numeratorOf, ZT.subst]

theorem bit_of_gap (c e F : PTm n) (h : Γ ⊢[PRAAx] gapAbove c e F) :
    Γ ⊢[PRAAx] gapBit c e F ≐ one := eqb_of_eq h

theorem gap_of_bit (c e F : PTm n) (h : Γ ⊢[PRAAx] gapBit c e F ≐ one) :
    Γ ⊢[PRAAx] gapAbove c e F := Common.eq_of_eqb h

theorem gap_bit_cases (c e F : PTm n) :
    Γ ⊢[PRAAx] (gapBit c e F ≐ zero) ⋎ (gapBit c e F ≐ one) :=
  Common.eqb_zero_or_one _ _

/-- The bit zero excludes the gap. -/
theorem no_gap_of_bit (c e F : PTm n) (h : Γ ⊢[PRAAx] gapBit c e F ≐ zero) :
    Γ ⊢[PRAAx] neg (gapAbove c e F) :=
  .impI (succ_ne_zero' _ ((bit_of_gap c e F Prf.hyp0).eqSymm.eqTrans h.wk))

/-- Without the gap the bit is zero. -/
theorem bit_of_no_gap (c e F : PTm n) (h : Γ ⊢[PRAAx] neg (gapAbove c e F)) :
    Γ ⊢[PRAAx] gapBit c e F ≐ zero :=
  .orE (gap_bit_cases c e F) Prf.hyp0 (.botE _ (.impE h.wk (gap_of_bit c e F Prf.hyp0)))

theorem gap_bit_congr {c c' e e' F F' : PTm n} (hc : Γ ⊢[PRAAx] c ≐ c')
    (he : Γ ⊢[PRAAx] e ≐ e') (hF : Γ ⊢[PRAAx] F ≐ F') :
    Γ ⊢[PRAAx] gapBit c e F ≐ gapBit c' e' F' := by
  ipra_congr (gapBit (var 0) (var 1) (var 2) : PTm 3) with [hc, he, hF]

/-- The gap is invariant under a derived equation of the stage. -/
theorem gap_stage_congr (ctr : PTm 2) {t t' : PTm n} (x ρ e F : PTm n) (ht : Γ ⊢[PRAAx] t ≐ t')
    (h : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr t x) ρ)) e F) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr t' x) ρ)) e F :=
  gap_of_bit _ e F
    ((gap_bit_congr (congrFst (qsub_congr (congrInst2 ctr ht.eqSymm (.eqRefl x)) (.eqRefl ρ)))
      (.eqRefl e) (.eqRefl F)).eqTrans (bit_of_gap _ e F h))

/-! ## The search -/

/-- The datum of the search: the datum of the path, the point and the gap. -/
def gapData (x ρ e F : PTm n) : PTm n := pairT (pairT x ρ) (pairT e F)

/-- The key of the search: the bit of the gap at the stage `var 0 + 1`, for the datum `var 1`. -/
def gapKey (ctr : PTm 2) : PTm 2 :=
  gapBit (fstT (qsub (inst2 ctr (succ (var 0)) (fstT (fstT (var 1)))) (sndT (fstT (var 1)))))
    (fstT (sndT (var 1))) (sndT (sndT (var 1)))

theorem gap_key_raw (ctr : PTm 2) (i D : PTm n) :
    inst2 (gapKey ctr) i D =
      gapBit (fstT (qsub (inst2 ctr (succ i) (fstT (fstT D))) (sndT (fstT D))))
        (fstT (sndT D)) (sndT (sndT D)) := by
  show Syn.subst ![i, D] (gapKey ctr) = _
  simp [gapKey]

theorem gap_key_at (ctr : PTm 2) (i x ρ e F : PTm n) :
    Γ ⊢[PRAAx] inst2 (gapKey ctr) i (gapData x ρ e F) ≐
      gapBit (fstT (qsub (inst2 ctr (succ i) x) ρ)) e F := by
  rw [gap_key_raw]
  exact gap_bit_congr
    (congrFst (qsub_congr
      (congrInst2 ctr (.eqRefl (succ i))
        ((congrFst (fst_pair (pairT x ρ) (pairT e F))).eqTrans (fst_pair x ρ)))
      ((congrSnd (fst_pair (pairT x ρ) (pairT e F))).eqTrans (snd_pair x ρ))))
    ((congrFst (snd_pair (pairT x ρ) (pairT e F))).eqTrans (fst_pair e F))
    ((congrSnd (snd_pair (pairT x ρ) (pairT e F))).eqTrans (snd_pair e F))

/-- **The last stage**: the least `i < N` such that the stage `i + 1` fails
`re (ctr(i+1,x) − ρ) ≥ e/F`, and `N` if there is none. -/
def lastStage (ctr : PTm 2) (N x ρ e F : PTm n) : PTm n :=
  LeanProofs.IPRA.Search.mu (gapKey ctr) N (gapData x ρ e F)

theorem last_stage_bound (ctr : PTm 2) (N x ρ e F : PTm n) :
    Γ ⊢[PRAAx] le (lastStage ctr N x ρ e F) N :=
  (LeanProofs.IPRA.Search.search_spec (f := gapKey ctr) N zero (gapData x ρ e F)).andE₁

/-- Every stage `j + 1` with `j < lastStage` has the gap. -/
theorem last_stage_before (ctr : PTm 2) (N x ρ e F j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (lastStage ctr N x ρ e F)) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr (succ j) x) ρ)) e F :=
  .orE (gap_bit_cases (fstT (qsub (inst2 ctr (succ j) x) ρ)) e F)
    (.botE _ (.impE (LeanProofs.IPRA.Search.search_minimal (f := gapKey ctr) hj).wk
      ((gap_key_at ctr j x ρ e F).eqTrans Prf.hyp0)))
    (gap_of_bit _ e F Prf.hyp0)

/-- **The last stage has the gap**, if the stage `0` has it. -/
theorem last_stage_gap (ctr : PTm 2) (N x ρ e F : PTm n)
    (start : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr zero x) ρ)) e F) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr (lastStage ctr N x ρ e F) x) ρ)) e F :=
  .orE (zero_or_succ (lastStage ctr N x ρ e F))
    (gap_stage_congr ctr x ρ e F
      (Prf.hyp0 : ((lastStage ctr N x ρ e F ≐ zero) :: Γ) ⊢[PRAAx]
        lastStage ctr N x ρ e F ≐ zero).eqSymm start.wk)
    (gap_stage_congr ctr x ρ e F
      (Prf.hyp0 : ((lastStage ctr N x ρ e F ≐ succ (pred (lastStage ctr N x ρ e F))) :: Γ) ⊢[PRAAx]
        lastStage ctr N x ρ e F ≐ succ (pred (lastStage ctr N x ρ e F))).eqSymm
      (last_stage_before ctr N x ρ e F (pred (lastStage ctr N x ρ e F)) (Common.pred_lt Prf.hyp0)))

/-- **The stage after the last stage fails the gap**, if the search stopped before `N`. -/
theorem last_stage_next (ctr : PTm 2) (N x ρ e F : PTm n)
    (hlt : Γ ⊢[PRAAx] lt (lastStage ctr N x ρ e F) N) :
    Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub (inst2 ctr (succ (lastStage ctr N x ρ e F)) x) ρ)) e F) :=
  no_gap_of_bit _ e F
    ((gap_key_at ctr (lastStage ctr N x ρ e F) x ρ e F).eqSymm.eqTrans
      (Prf.impE (LeanProofs.IPRA.Search.search_spec (f := gapKey ctr) N zero
        (gapData x ρ e F)).andE₂.andE₁ hlt))

/-- **The search stops before `N`** if some stage `i + 1`, `i < N`, fails the gap. -/
theorem last_stage_passed (ctr : PTm 2) (N x ρ e F i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (fail : Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub (inst2 ctr (succ i) x) ρ)) e F)) :
    Γ ⊢[PRAAx] lt (lastStage ctr N x ρ e F) N :=
  (LeanProofs.IPRA.Search.search_found (f := gapKey ctr)
    ((gap_key_at ctr i x ρ e F).eqTrans (bit_of_no_gap _ e F fail)) hi).andE₁

/-! ## One step of the path -/

/-- `M ∸ t·q ≤ (M ∸ (t+1)·q) + q`. -/
theorem monus_step (M t q : PTm n) :
    Γ ⊢[PRAAx] le (monus M (t * q)) (monus M (succ t * q) + q) :=
  .orE (le_total (t * q) M)
    (by
      have e := natEq (eq_add_of_le (Prf.hyp0 : (le (t * q) M :: Γ) ⊢[PRAAx] le (t * q) M))
      have m := Common.le_add_monus (Γ := le (t * q) M :: Γ) M (succ t * q)
      ipra_le sl m with e)
    (le_congr (Prf.hyp0 : (le M (t * q) :: Γ) ⊢[PRAAx] monus M (t * q) ≐ zero).eqSymm (.eqRefl _)
      (zero_le _))

/-- **One step of a path `a/b + r`**: `a ≤ a′ + sn` gives
`re (a/b + r − ρ) ≤ re (a′/b + r − ρ) + sn/b`. -/
theorem centre_gap_upper (a a' b r ρ sn : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le a (a' + sn)) :
    Γ ⊢[PRAAx] upper (fstT (qsub (qadd (stageCentre a b zero) r) ρ))
      (fstT (qsub (qadd (stageCentre a' b zero) r) ρ)) sn b := by
  have ra := RationalRepresentations.represents_add _ (RationalArithmetic.negative (fstT ρ)) _ _ _ _
    (RationalRepresentations.represents_add _ (fstT r) _ _ _ _
      (RationalRepresentations.represents_add (fstT (radiusPoint a b))
        (RationalArithmetic.negative (fstT (radiusPoint zero one))) _ _ _ _
        (radius_represents (Γ := Γ) a b hb).andE₁
        (RationalRepresentations.represents_negative _ _ _
          (radius_represents (Γ := Γ) zero one (le_refl one)).andE₁))
      (RationalRepresentations.represents_self (fstT r)))
    (RationalArithmetic.negative_value (fstT ρ))
  have ra' := RationalRepresentations.represents_add _ (RationalArithmetic.negative (fstT ρ)) _ _ _ _
    (RationalRepresentations.represents_add _ (fstT r) _ _ _ _
      (RationalRepresentations.represents_add (fstT (radiusPoint a' b))
        (RationalArithmetic.negative (fstT (radiusPoint zero one))) _ _ _ _
        (radius_represents (Γ := Γ) a' b hb).andE₁
        (RationalRepresentations.represents_negative _ _ _
          (radius_represents (Γ := Γ) zero one (le_refl one)).andE₁))
      (RationalRepresentations.represents_self (fstT r)))
    (RationalArithmetic.negative_value (fstT ρ))
  have hE : Γ ⊢[PRAAx] le one (b * one * denominatorOf (fstT r) * denominatorOf (fstT ρ)) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hb (le_refl one))
      (RationalArgmin.denominator_positive _)) (RationalArgmin.denominator_positive _)
  refine upper_congr
    ((real_difference (qadd (stageCentre a b zero) r) ρ).eqTrans
      (RationalAlgebra.add_congr (centre_real a b r) (.eqRefl _))).eqSymm
    ((real_difference (qadd (stageCentre a' b zero) r) ρ).eqTrans
      (RationalAlgebra.add_congr (centre_real a' b r) (.eqRefl _))).eqSymm
    (.eqRefl sn) (.eqRefl b)
    (RationalRepresentedUpper.from_signed _ _ _ _ _ _ sn b hE hE ra ra'
      (zle_of_toZ (monus (a' + sn) a *
        ((b * one * denominatorOf (fstT r) * denominatorOf (fstT ρ)) *
          (b * one * denominatorOf (fstT r) * denominatorOf (fstT ρ)))) ?_))
  have e := natEq (eq_add_of_le h)
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, radiusNumerator,
    ComplexLogarithmRemainder.eval_re_code, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
  ipra_simps
  linear_combination
    (-(𝔞 b * 𝔞 (denominatorOf (fstT r)) * 𝔞 (denominatorOf (fstT ρ))) ^ 2) * e

/-- **One stage of the stage path**: `re (c(t,x) − ρ) ≤ re (c(t+1,x) − ρ) + (u·w)/(w·2v′)`. -/
theorem join_gap_upper (g : Grid) (r0 : PTm 1) (t x ρ : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] upper (fstT (qsub (inst2 (joinCentre g r0) t x) ρ))
      (fstT (qsub (inst2 (joinCentre g r0) (succ t) x) ρ))
      (scalarAt g.shiftNumerator x * scalarAt g.kernelDenominator x) (familyDenominator g x) := by
  simp only [join_centre_at]
  exact centre_gap_upper _ _ _ _ ρ _ (family_denominator_positive g x hw hv)
    (le_congr (kernel_numerator_at g t x).eqSymm
      (congrAdd (kernel_numerator_at g (succ t) x).eqSymm (.eqRefl _))
      (monus_step _ t _))

#print axioms last_stage_gap
#print axioms last_stage_next
#print axioms last_stage_passed
#print axioms centre_gap_upper
#print axioms join_gap_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreStage
