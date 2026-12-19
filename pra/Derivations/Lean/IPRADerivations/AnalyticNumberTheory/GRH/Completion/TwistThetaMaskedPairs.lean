import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairReindex

/-! Split the actual timed pair fold into the two outcomes of its own
square test, on the same enumeration used by the reciprocal bounds. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMaskedPairs

open_ipra
open LeanProofs.IPRA.Analysis
open TwistSquarePairIndex (pairSize squareBit square_cases subst_squareBit)
open TwistSquarePairReindex (squareRows square_at)
open Riemann.ZeroTest (selectAt selectAt_of_eq_zero selectAt_of_eq_succ subst_selectAt)
open GaussianRationalHorner (qadd qmul qzero subst_qmul subst_qzero)

open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_left)
open GaussianTranslatedNonconstant (recode recode_canonical)
open GaussianRationalPermutationSum (sum_recode inst2_recodeBody)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianDominantPairAlgebra (radiusPoint)
open TwistThetaFamilyReindex (familyData subst_familyData)
open TwistThetaCharacterFold (weightBody pairWeight weight_at)
open TwistThetaTimedMoment (timedMoment timed_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonsquareRows (f : PTm 2) : PTm 2 :=
  selectAt (squareBit (fstT (var 1)) (var 0)) (inst2 f (var 0) (sndT (var 1))) qzero

theorem nonsquare_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (nonsquareRows f) i (pairT N x) ≐
      selectAt (squareBit N i) (inst2 f i x) qzero := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N x] (nonsquareRows f) ≐
    selectAt (squareBit N i) (inst2 f i x) qzero
  simp only [nonsquareRows, subst_selectAt, subst_squareBit, subst_inst2, subst_qzero,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_rw* [fst_pair, snd_pair]

private theorem mask_add_at (f : PTm 2) (N x i : PTm n) :
    Γ ⊢[PRAAx] qadd (inst2 (squareRows f) i (pairT N x)) (inst2 (nonsquareRows f) i (pairT N x)) ≐
      recode (inst2 f i x) := by
  let w := inst2 f i x
  refine (qadd_congr (square_at f N x i) (nonsquare_at f N x i)).eqTrans ?_
  ipra_rcases (square_cases N i) as square | nonsquare
  · refine (qadd_congr (selectAt_of_eq_succ qzero w square)
      (selectAt_of_eq_succ w qzero square)).eqTrans ?_
    exact (qadd_recode_left w qzero).eqSymm.eqTrans (qadd_zero_right _ (recode_canonical w))
  · exact qadd_congr (selectAt_of_eq_zero qzero w nonsquare)
      (selectAt_of_eq_zero w qzero nonsquare)

/-- The original numerical pair mask gives a partition of the fold,
including raw coefficient codes and the empty cutoff. -/
theorem split_pair_fold (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum f (pairSize N) x ≐
      qadd (sum (squareRows f) (pairSize N) (pairT N x))
        (sum (nonsquareRows f) (pairSize N) (pairT N x)) := by
  refine (sum_recode f (pairSize N) x).eqSymm.eqTrans ?_
  ipra_qsum_congr using [subst_pairT]
  exact (mask_add_at f (Syn.shift N) (Syn.shift x) (var 0)).eqSymm

/-- In the pair payload, the first coordinate of the following pair
stores time, and the remaining data stores the family cutoff and coefficients. -/
def timedRows (f : PTm 2) : PTm 2 :=
  let d := var 1
  qmul (fstT (sndT d)) (inst2 (weightBody f) (var 0) (pairT (fstT d) (sndT (sndT d))))

theorem timed_row_at (f : PTm 2) (N X i x S : PTm n) :
    Γ ⊢[PRAAx] inst2 (timedRows f) i (pairT N (pairT S (pairT X x))) ≐
      qmul S (inst2 (weightBody f) i (familyData N X x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT N (pairT S (pairT X x))] (timedRows f) ≐
    qmul S (inst2 (weightBody f) i (familyData N X x))
  simp only [timedRows, subst_qmul, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, familyData]
  ipra_rw* [fst_pair, snd_pair]

/-- Read the actual timed row as the scalar time times the collapsed pair. -/
theorem timed_pair_at (f : PTm 2) (N X i x S : PTm n) :
    Γ ⊢[PRAAx] inst2 (timedRows f) i (pairT N (pairT S (pairT X x))) ≐
      qmul S (pairWeight f N X i x) :=
  (timed_row_at f N X i x S).eqTrans (qmul_congr (.eqRefl S) (weight_at f N X i x))

/-- The actual timed moment is the sum of its two masked pair folds. -/
theorem timed_split (f : PTm 2) (N X U V x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let d := pairT N (pairT (radiusPoint U V) (pairT X x))
    Γ ⊢[PRAAx] timedMoment f N X U V x ≐
      qadd (sum (squareRows (timedRows f)) (pairSize N) (pairT N d))
        (sum (nonsquareRows (timedRows f)) (pairSize N) (pairT N d)) := by
  intro d
  refine (timed_fold f N X U V x hN).eqTrans (Prf.eqTrans ?_ (split_pair_fold (timedRows f) N d))
  dsimp only [d]
  ipra_qsum_congr using [subst_pairT, subst_familyData, GaussianDominantPairAlgebra.subst_radiusPoint]
  exact (timed_row_at f (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift x)
    (radiusPoint (Syn.shift U) (Syn.shift V))).eqSymm

#print axioms split_pair_fold
#print axioms timed_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMaskedPairs
