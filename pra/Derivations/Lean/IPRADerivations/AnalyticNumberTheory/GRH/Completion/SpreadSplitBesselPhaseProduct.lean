import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianCenteredProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhaseMean
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentCoset

/-! # Autocorrelation at one place

Off the subgroup the two supports are disjoint. On the subgroup the
translated and untranslated phase rows have zero sum, and whenever
the initial phase is trivial the second value is the translating
coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (field subst_field)
open SpreadGramError (unitFraction subst_unitFraction)
open SpreadClassMass (unit_miss)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero qmul qadd subst_qzero subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (natScale subst_natScale)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr qmul_zero_left qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g j i x : PTm n} {X : PTm 2}

def phaseProducts (X : PTm 2) (q r k f g x : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (dimension (Syn.shift r) (Syn.shift k)) (Syn.shift f)) ⟶
    inst2 X (var 0) (Syn.shift x) ≐
      qmul (atRank (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift f) (var 0))
        (atRank (Syn.shift q) (Syn.shift r) (Syn.shift k) (Syn.shift f)
          (Tuple.move false (Syn.shift q) (dimension (Syn.shift r) (Syn.shift k)) (Syn.shift f) (Syn.shift g) (var 0))))

ipra_subst phaseProducts [Syn.subst_shift,Syn.shift_subst,subst_atRank,Tuple.subst_move,
  subst_dimension,Tuple.subst_total,subst_qmul]

theorem phaseProducts_at (h : Γ ⊢[PRAAx] phaseProducts X q r k f g x)
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f)) :
    Γ ⊢[PRAAx] inst2 X j x ≐ qmul (atRank q r k f j)
      (atRank q r k f (Tuple.move false q (dimension r k) f g j)) := by
  ipra_elim h at j with [hj] using [phaseProducts,Tuple.subst_total,subst_dimension,subst_atRank,Tuple.subst_move,subst_qmul]

private theorem restrict_phase (e : Γ ⊢[PRAAx] field q (dimension r k))
    (h : Γ ⊢[PRAAx] phaseProducts X q r k f g x) :
    Γ ⊢[PRAAx] sum (selected X pureFrom) (pw q (upper r k*f)) (pairT (params q r k f) x) ≐
      sum X (Tuple.total q (dimension r k) f) x := by
  refine restrict_sum _ _ _ _ _ _ _ (pure_slots f e) ?_
  unfold vanishesOff
  ipra_enter [hj,out] with [e,h] using [subst_params,subst_dimension,subst_upper,subst_field,
    subst_phaseProducts,subst_qzero,Tuple.subst_total,pw,subst_ap2]
  ipra_rw [pureTo_at] at out
  exact (phaseProducts_at h hj).eqTrans
    ((qmul_congr (rationalAt_miss e hj out) (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem selected_product (e : Γ ⊢[PRAAx] field q (dimension r k))
    (h : Γ ⊢[PRAAx] phaseProducts X q r k f g x)
    (hi : Γ ⊢[PRAAx] lt i (pw q (upper r k*f))) :
    let j := pureIndex q r k f i
    Γ ⊢[PRAAx] inst2 (selected X pureFrom) i (pairT (params q r k f) x) ≐
      qmul (atRank q r k f j) (atRank q r k f (Tuple.move false q (dimension r k) f g j)) :=
  (selected_at _ _ _ _ _).eqTrans ((congrInst2 _ (pureFrom_at _ _ _ _ _) (.eqRefl _)).eqTrans
    (phaseProducts_at h (pureIndex_spec e hi).andE₁))

private theorem centered_entry (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f j) :
    let u := atRank q r k f g
    let v := atRank q r k f j
    let w := atRank q r k f (Tuple.move false q (dimension r k) f g j)
    Γ ⊢[PRAAx] qmul v w ≐ qadd (qmul u v) (qmul (unitFraction (pred q)) (qsub u w)) := by
  ipra_cases eq_or_ne (rankPhase q r k f j) zero as [hit,miss] with [e,hg,hj,a,b]
  · refine GaussianCenteredProduct.hit _ _ ?_
    have h := (phase_mul e.andE₁ hg hj a b).eqTrans
      ((congrAp2 remF ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _)) (.eqRefl _)).eqTrans
        (Euler.rem_small e.andE₁ (phase_lt e.andE₁ hg a)))
    exact (rationalAt_pure e (Tuple.move_lt false e.andE₁ hg hj) (pure_mul e.andE₁ hg hj a b)).eqTrans
      ((phase_congr _ h).eqTrans (rationalAt_pure e hg a).eqSymm)
  exact GaussianCenteredProduct.miss _ _ ((rationalAt_pure e hj b).eqTrans (unit_miss _ _ _ miss))

private theorem pure_product (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (h : Γ ⊢[PRAAx] phaseProducts X q r k f g x) :
    Γ ⊢[PRAAx] sum (selected X pureFrom) (pw q (upper r k*f)) (pairT (params q r k f) x) ≐
      natScale (pw q (upper r k*f)) (qmul (unitFraction (pred q)) (atRank q r k f g)) := by
  refine GaussianCenteredProduct.centered_sum (selected X pureFrom) phaseRow phaseRow
    (pw q (upper r k*f)) (pairT (params q r k f) x) (phaseData q r k f zero) (phaseData q r k f g)
    (atRank q r k f g) (unitFraction (pred q))
    (phaseRow_zero zero e hr hf) (phaseRow_zero g e hr hf) ?_
  ipra_enter [hi] with [e,hg,a,h] using [subst_phaseData,subst_params,subst_dimension,subst_upper,
    subst_field,subst_pure,subst_phaseProducts,Tuple.subst_total,subst_atRank,subst_unitFraction,
    subst_qmul,subst_qadd,subst_qsub,pw,subst_ap2]
  have b := pureIndex_spec e hi
  exact (selected_product e h hi).eqTrans ((centered_entry e hg b.andE₁ a b.andE₂.andE₁).eqTrans
    (qadd_congr (qmul_congr (.eqRefl _) (phaseRow_initial e hi).eqSymm)
      (qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) (phaseRow_at e hg a hi).eqSymm))))

theorem phase_product (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (h : Γ ⊢[PRAAx] phaseProducts X q r k f g x) :
    Γ ⊢[PRAAx] sum X (Tuple.total q (dimension r k) f) x ≐
      natScale (pw q (upper r k*f)) (qmul (unitFraction (pred q)) (atRank q r k f g)) := by
  refine (restrict_phase e h).eqSymm.eqTrans ?_
  ipra_cases lt_or_le (pureSlot q r k f g) (pw q (upper r k*f)) as [u,out] with [e,hr,hf,hg,h]
  · exact pure_product e hr hf hg (pure_of_slot e.andE₁ u) h
  have z : _ ⊢[PRAAx] atRank q r k f g ≐ qzero := rationalAt_miss e hg out
  ipra_rw [z] using [subst_natScale,subst_qmul]
  refine Prf.eqTrans ?_ (show _ ⊢[PRAAx] qzero ≐ natScale (pw q (upper r k*f))
    (qmul (unitFraction (pred q)) qzero) by ipra_gauss_eq)
  ipra_qsum_zero [hi] with [e,hg,h,out] using [subst_field,Tuple.subst_total,subst_dimension,
    subst_phaseProducts,subst_upper,subst_pureSlot,subst_params,pw,subst_ap2]
  have b := pureIndex_spec e hi
  have d := outside_product e.andE₁ hg b.andE₁ b.andE₂.andE₁ out
  have v := rationalAt_miss e (Tuple.move_lt false e.andE₁ hg b.andE₁) d
  exact (selected_product e h hi).eqTrans ((qmul_congr (.eqRefl _) v).eqTrans (qmul_zero_right _))

#print axioms phase_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
