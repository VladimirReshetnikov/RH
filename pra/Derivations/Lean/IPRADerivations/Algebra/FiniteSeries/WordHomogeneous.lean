import IPRADerivations.Algebra.FiniteSeries.EulerLinear
import IPRADerivations.Algebra.FiniteSeries.OffsetPower

/-! # Series supported in one total degree

Euler weight alone can identify different degrees at finite
characteristic. The support condition below singles out an actual
degree, independently of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordHomogeneous (q F d L a A : PTm n) :=
  Fm.all (lt (var 0) (wordLength (Syn.shift d) (Syn.shift L)) ⟶
    neg (quo (var 0) (wordBlock (Syn.shift d) (Syn.shift L)) ≐ Syn.shift a) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst wordHomogeneous [Syn.subst_shift,Syn.shift_subst,subst_wordLength,subst_wordBlock,
  subst_entry,subst_coeffZero,neg,quo]

theorem word_homogeneous_at (q F d L a A i : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (off : Γ ⊢[PRAAx] neg (quo i (wordBlock d L) ≐ a)) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hom at i with [hi,off] using [wordHomogeneous,subst_wordLength,subst_wordBlock,
    subst_entry,subst_coeffZero,neg,quo]

theorem word_homogeneous_vanish (q F d L a A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d L) A (wordBlock d L * a) := by
  unfold jetVanish
  ipra_enter [hi,low] with [hom] using [subst_wordHomogeneous,subst_wordLength,subst_wordBlock]
  exact word_homogeneous_at _ _ _ _ _ _ _ hom hi
    (Common.ne_of_lt (Division.quo_lt_of_lt_mul (word_block_pos _ _) low))

theorem word_homogeneous_act (q F R S d L a X A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L a (jetAct q F R S (wordLength d L) X A) := by
  unfold wordHomogeneous
  ipra_enter [hi,off] with [hom] using [subst_wordHomogeneous,subst_wordLength,subst_wordBlock,subst_jetAct]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (word_homogeneous_at _ _ _ _ _ _ _ hom hi off)).eqTrans
    (empty_product _ _ _ _ _)

/-- Any degree-dependent weight is constant on a homogeneous series. -/
theorem homogeneous_weights (f : PTm 2) (q F d L a A x : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] degreeWeights f q F d L A x ≐ jetScale q F (wordLength d L) (inst2 f a x) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom] using [subst_wordHomogeneous,subst_degreeWeights,
    subst_wordLength,subst_inst2,subst_jetScale]
  refine (degree_weight_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)
  ipra_scope i sh Δ shifting [d,L,a]
  ipra_cases (eq_or_ne (quo i (wordBlock d' L')) a') as [hit,off] with [hom,hi]
  · ipra_rw [hit] using [subst_coeffScale,subst_inst2]
  · have nil := word_homogeneous_at _ _ _ _ _ _ _ hom hi off
    ipra_rw [nil,scalar_zero_vec,scalar_zero_vec] using [subst_coeffScale]

theorem word_euler_homogeneous (q F d L a A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] wordEuler q F d L A ≐ jetScale q F (wordLength d L) a A := by
  refine (homogeneous_weights (var 0) _ _ _ _ _ _ zero hom).eqTrans ?_
  ipra_eval [subst_jetScale]

theorem word_linear_of_homogeneous (q F d L A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one A)
    (fixed : Γ ⊢[PRAAx] jetScale q F (wordLength d L) one A ≐ A) :
    Γ ⊢[PRAAx] wordLinear q F d L A :=
  (word_euler_homogeneous _ _ _ _ _ _ hom).eqTrans fixed

theorem word_linear_act_of_homogeneous (q F R S d L X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one A) :
    Γ ⊢[PRAAx] wordLinear q F d L (jetAct q F R S (wordLength d L) X A) := by
  refine word_linear_of_homogeneous _ _ _ _ _ (word_homogeneous_act _ _ _ _ _ _ _ _ _ hom) ?_
  have eq := jet_const_mul q F R S (wordLength d L) X A hq
  exact (jet_scale_congr _ _ _ (.eqRefl _) eq.eqSymm).eqTrans
    ((jet_scale_one_product _ _ _ _ _ _ _ hq).eqTrans eq)

theorem homogeneous_offset (q F d L p a A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] offsetDilation q F d L p a A ≐ jetScale q F (wordLength d L) one A := by
  unfold offsetDilation
  refine (homogeneous_weights _ _ _ _ _ _ _ _ hom).eqTrans (jet_scale_congr _ _ _ ?_ (.eqRefl _))
  have split : Γ ⊢[PRAAx] inst2 (pw (fstT (var 1)) (monus (var 0) (sndT (var 1)))) a (pairT p a) ≐
      pw p (monus a a) := by ipra_eval [pw]
  exact split.eqTrans ((congrAp2 powF (monus_self _) (.eqRefl _)).eqTrans (pw_zero _))

theorem offset_linear_power (q F R S d L p A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one A) :
    let P := jetPower q F R S (wordLength d L) A i
    Γ ⊢[PRAAx] offsetDilation q F d L p i P ≐ P := by
  dsimp only
  have e := offset_dilation_power q F R S d L p one A i hq hF hR hA
    (word_homogeneous_vanish _ _ _ _ _ _ hom)
  ipra_rw [one_mul] at e using [subst_offsetDilation]
  refine e.eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ (homogeneous_offset _ _ _ _ _ _ _ hom) (.eqRefl _)).eqTrans
    (jet_power_scale_one _ _ _ _ _ _ _ hq hF hR)

theorem offset_linear_act_power (q F R S d L p X A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one A) :
    let N := wordLength d L
    let P := jetAct q F R S N X (jetPower q F R S N A i)
    Γ ⊢[PRAAx] offsetDilation q F d L p i P ≐ P := by
  refine (degree_weights_act _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (offset_linear_power _ _ _ _ _ _ _ _ _ hq hF hR hA hom)

#print axioms word_homogeneous_at
#print axioms word_homogeneous_vanish
#print axioms word_homogeneous_act
#print axioms homogeneous_weights
#print axioms word_euler_homogeneous
#print axioms word_linear_of_homogeneous
#print axioms word_linear_act_of_homogeneous
#print axioms homogeneous_offset
#print axioms offset_linear_power
#print axioms offset_linear_act_power

end LeanProofs.IPRA.Algebra.FiniteSeries
