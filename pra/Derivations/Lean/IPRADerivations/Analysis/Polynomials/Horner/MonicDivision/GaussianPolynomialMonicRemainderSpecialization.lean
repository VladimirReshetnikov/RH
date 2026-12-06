import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicHornerReduction
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReconstruction
import IPRADerivations.Core.BinderTactics

/-! # Coefficientwise specialization of the existing bivariate monic remainder -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMonicRemainderSpecialization

open_ipra
open GaussianPolynomialMonicCompanion
  (values valuesBody values_length values_lookup values_congr subst_values monicValues subst_monicValues
    companion specialized_entry rowShape subst_rowShape row_shape_at)
open GaussianPolynomialMonicHornerReduction
  (advance stage subst_stage stage_zero stage_succ stage_shape zeroRows zero_rows_lookup width)
open GaussianPolynomialConstantInjection (inject evaluation_before_last evaluation_last_at)
open GaussianRationalHorner (evaluate horner_canonical qzero qadd)
open GaussianRationalMonicReduction
  (remainder remainderNext subst_remainderNext subst_remainder remainder_zero remainder_succ constant)
open GaussianRationalPolynomialBuffers (zeros zerosBody zeros_lookup zeros_evaluation added_lookup addBody)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMonicReconstruction (constant_congr constant_padded spike_hit spike_miss different_of_lt)
open GaussianRationalLinearProduct (padded_inside)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sequences_equal_of_entries (f g : PTm 2) (N x y : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (sequence f N x)) (var 0) ≐ entry (Syn.shift (sequence g N y)) (var 0))) :
    Γ ⊢[PRAAx] sequence f N x ≐ sequence g N y := by
  apply sequence_congr_bounded f g N x y
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (Syn.shift N) := Prf.hyp0
  have row : Δ ⊢[PRAAx] entry (sequence f (Syn.shift N) (Syn.shift x)) i ≐
      entry (sequence g (Syn.shift N) (Syn.shift y)) i := by
    simpa only [Δ, i, Syn.shift, Foundations.MasterCertificate.subst_sequence] using rows.allOpen.wk.impE hi
  exact (sequence_decode f (x := Syn.shift x) hi).eqSymm.eqTrans
    (row.eqTrans (sequence_decode g (x := Syn.shift y) hi))

private theorem zero_values (m a x : PTm n) : Γ ⊢[PRAAx] values (zeroRows m a) m x ≐ zeros m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] using [subst_values, GaussianPolynomialMonicHornerReduction.subst_zeroRows,
    GaussianRationalPolynomialBuffers.subst_zeros, subst_entry]
  let sh := fun t : PTm n => Syn.shift t
  exact (values_lookup _ _ _ _ hi).eqTrans
    ((GaussianPolynomialMonicCompanion.evaluation_congr (zero_rows_lookup (sh m) (sh a) (var 0) hi) (.eqRefl _)).eqTrans
      ((zeros_evaluation _ _).eqTrans (zeros_lookup _ _ hi).eqSymm))

private theorem constant_before_last (w m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt (succ i) m) : Γ ⊢[PRAAx] entry (constant w m) i ≐ qzero := by
  let p := pred m
  have last := Common.pos_of_one_le hm
  have hlt : Γ ⊢[PRAAx] lt i p := (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) last hi)
  exact (entry_congr (constant_congr (.eqRefl _) last) (.eqRefl _)).eqTrans
    ((padded_inside _ _ _ (lt_of_lt_of_le hlt (le_succ_self p))).eqSymm.eqTrans
      ((constant_padded w p i).eqTrans (spike_miss _ _ _ (different_of_lt hlt))))

private theorem constant_last (w m i : PTm n) (hi : Γ ⊢[PRAAx] succ i ≐ m) :
    Γ ⊢[PRAAx] entry (constant w m) i ≐ w :=
  (entry_congr (constant_congr (.eqRefl _) hi.eqSymm) (.eqRefl _)).eqTrans
    ((padded_inside _ _ _ (le_refl (succ i))).eqSymm.eqTrans
      ((constant_padded w i i).eqTrans (spike_hit _ _ _ (.eqRefl _))))

private theorem advance_entry (F H R m a c j x i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hR : Γ ⊢[PRAAx] rowShape R m (width a c j))
    (hIn : Γ ⊢[PRAAx] length (entry H j) ≐ succ a) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values (advance F H m a c j R) m x) i ≐
      entry (remainderNext (monicValues F m x) (values R m x) m (evaluate (entry H j) x)) i := by
  let A := companion F R m (width a c j) c
  let B := GaussianRationalMonicCompanion.companionY (monicValues F m x) (values R m x) m
  let C := entry H j
  let w := evaluate C x
  have stored : Γ ⊢[PRAAx] GaussianPolynomialMultiplicationMatrix.stored A m (a+succ j*c) :=
    GaussianPolynomialMultiplicationMatrix.stored_congr (.eqRefl _) (.eqRefl _) (by unfold width; ipra_ring)
      (GaussianPolynomialMultiplicationMatrix.companion_stored _ _ _ _ _)
  have comp : Γ ⊢[PRAAx] entry (values A m x) i ≐ entry B i := specialized_entry _ _ _ _ _ _ _ hm hF hR hi
  have rhs := added_lookup B (constant w m) m i hi
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (entry B i) :=
    GaussianRationalHorner.canonical_congr
      (GaussianRationalMonicCompanion.companion_lookup _ _ _ _ (GaussianPolynomialMonicCompanion.monic_length _ _ _)
        (values_length _ _ _) hi) (GaussianRationalMetric.qsub_canonical _ _)
  refine .orE (lt_or_eq_of_le (show Γ ⊢[PRAAx] le (succ i) m from hi)) ?_ ?_
  · exact (evaluation_before_last A C m a (succ j*c) i x stored.andE₂.andE₁.wk hIn.wk Prf.hyp0).eqTrans
      (comp.wk.eqTrans ((GaussianReciprocalHorner.qadd_zero_right _
        canon.wk).eqSymm.eqTrans
            ((qadd_congr (.eqRefl _) (constant_before_last w m i hm.wk Prf.hyp0).eqSymm).eqTrans rhs.wk.eqSymm)))
  · exact (evaluation_last_at A C m a (succ j*c) i x stored.andE₂.andE₁.wk hIn.wk Prf.hyp0).eqTrans
      ((qadd_congr comp.wk (constant_last w m i Prf.hyp0).eqSymm).eqTrans rhs.wk.eqSymm)

private theorem advance_values (F H R m a c j x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hR : Γ ⊢[PRAAx] rowShape R m (width a c j))
    (hIn : Γ ⊢[PRAAx] length (entry H j) ≐ succ a) :
    Γ ⊢[PRAAx] values (advance F H m a c j R) m x ≐
      remainderNext (monicValues F m x) (values R m x) m (evaluate (entry H j) x) := by
  apply sequences_equal_of_entries
  ipra_enter [hi] with [hm, hF, hR, hIn]
    using [subst_rowShape, GaussianPolynomialMonicHornerReduction.subst_advance, GaussianPolynomialMonicHornerReduction.subst_width,
      subst_values, subst_monicValues, subst_remainderNext, subst_length, subst_entry]
  let sh := fun t : PTm n => Syn.shift t
  exact advance_entry (sh F) (sh H) (sh R) (sh m) (sh a) (sh c) (sh j) (sh x) (var 0) hm hF hR hIn hi

private def specializationLaw (F H m a c L x j : PTm n) : Fm PTm n := le j L ⟶
  values (stage F H m a c j) m x ≐ remainder (monicValues F m x) (values H L x) m j
ipra_subst specializationLaw

private theorem specialization_step (F H m a c L x j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a)
    (hj : Γ ⊢[PRAAx] lt j L) (ih : Γ ⊢[PRAAx] specializationLaw F H m a c L x j) :
    Γ ⊢[PRAAx] values (stage F H m a c (succ j)) m x ≐
      remainder (monicValues F m x) (values H L x) m (succ j) := by
  let P := monicValues F m x
  let S := values H L x
  let R := stage F H m a c j
  have old := ih.impE (le_of_lt hj)
  have new := (values_lookup H L x j hj).eqSymm
  have eq : Γ ⊢[PRAAx] remainderNext P (values R m x) m (evaluate (entry H j) x) ≐
      remainderNext P (remainder P S m j) m (entry S j) := by
    ipra_congr (remainderNext (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl P, old, .eqRefl m, new]
  exact (values_congr (stage_succ F H m a c j) (.eqRefl m) (.eqRefl x)).eqTrans
    ((advance_values F H R m a c j x hm hF (stage_shape _ _ _ _ _ _) (row_shape_at _ _ _ _ hH hj)).eqTrans
      (eq.eqTrans (remainder_succ P S m j).eqSymm))

/-- Specializing every literal row first gives the same actual remainder
buffer as specializing the output rows of the bivariate reduction. -/
theorem specialize_stage (F H m a c L x j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] values (stage F H m a c j) m x ≐ remainder (monicValues F m x) (values H L x) m j := by
  let sh := fun t : PTm n => Syn.shift t
  have all : Γ ⊢[PRAAx] .all (specializationLaw (sh F) (sh H) (sh m) (sh a) (sh c) (sh L) (sh x) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_specializationLaw]
    · exact .impI (((values_congr (stage_zero F H m a c) (.eqRefl m) (.eqRefl x)).eqTrans (zero_values m a x)).eqTrans
        (remainder_zero (monicValues F m x) (values H L x) m).eqSymm).wk
    · have hm₁ : Γ.map Fm.shift ⊢[PRAAx] le one (sh m) := Order.shift_one_le hm
      have hF₁ : Γ.map Fm.shift ⊢[PRAAx] rowShape (sh F) (sh m) (sh c) := by
        simpa only [sh, Fm.shift, Syn.shift, subst_rowShape] using hF.shift
      have hH₁ : Γ.map Fm.shift ⊢[PRAAx] rowShape (sh H) (sh L) (sh a) := by
        simpa only [sh, Fm.shift, Syn.shift, subst_rowShape] using hH.shift
      exact .impI (specialization_step (sh F) (sh H) (sh m) (sh a) (sh c) (sh L) (sh x) (var 0)
        hm₁.wk.wk hF₁.wk.wk hH₁.wk.wk Prf.hyp0 Prf.hyp1)
  have rule : Γ ⊢[PRAAx] specializationLaw F H m a c L x j := by
    ipra_simpa_inst [sh, subst_specializationLaw] using all.allE j
  exact rule.impE hj

end LeanProofs.IPRA.Analysis.GaussianPolynomialMonicRemainderSpecialization
