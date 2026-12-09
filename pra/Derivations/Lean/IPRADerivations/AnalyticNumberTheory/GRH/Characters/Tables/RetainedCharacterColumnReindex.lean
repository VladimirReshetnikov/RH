import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterTranslationInjective
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.Core.BinderTactics

/-! Multiplication by any original augmented row reindexes the exact
Gaussian sum that defines the retained character column. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnReindex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open FiniteInjectionInverse (injective sum_of_injection)
open GeneratedExponentTables (count subst_count)
open ChangedLevelCharacterSamples (sample subst_sample)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPermutationSum (boundedRange mappedBody inst2_mappedBody)
open RetainedCharacterColumn (characterColumn columnData columnBody column_body_at shift_columnData)
open RetainedCharacterAugmentedTable (translate translate_at)
open RetainedCharacterTranslationInjective (subst_translate translate_injective)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original retained observations with their one principal value. -/
def augmentedSample (q p u a : PTm n) : PTm n :=
  sel (eqb a (count q)) (naturalPoint (eqb (gcd u q) one)) (sample q a p u)

theorem subst_augmentedSample {k : ℕ} (σ : Fin n → PTm k) (q p u a : PTm n) :
    Syn.subst σ (augmentedSample q p u a) = augmentedSample (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ u) (Syn.subst σ a) := by
  simp only [augmentedSample,sel,subst_eqb,subst_count,subst_naturalPoint,subst_gcd',subst_sample,
    PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]

theorem augmented_sample_retained (q p u a : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] augmentedSample q p u a ≐ sample q a p u := sel_zero (eqb_of_ne (Common.ne_of_lt ha))

theorem augmented_sample_principal (q p u : PTm n) :
    Γ ⊢[PRAAx] augmentedSample q p u (count q) ≐ naturalPoint (eqb (gcd u q) one) := sel_one (eqb_of_eq (.eqRefl _))

def data (q p u b : PTm n) : PTm n := pairT (pairT q b) (pairT p u)

ipra_subst data [subst_pairT]

def sampleBody : PTm 2 :=
  let x := var 1
  augmentedSample (fstT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def translationBody : PTm 2 :=
  let x := fstT (var 1)
  translate (fstT x) (var 0) (sndT x)

theorem sample_body_at (q p u b a : PTm n) :
    Γ ⊢[PRAAx] inst2 sampleBody a (data q p u b) ≐ augmentedSample q p u a := by
  let x := data q p u b
  have l : Γ ⊢[PRAAx] fstT x ≐ pairT q b := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT x ≐ pairT p u := snd_pair _ _
  simp only [sampleBody,inst2,subst_augmentedSample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst l).eqTrans (fst_pair _ _),(congrFst r).eqTrans (fst_pair _ _),
      (congrSnd r).eqTrans (snd_pair _ _),.eqRefl a] using [subst_augmentedSample]

theorem translation_body_at (q p u b a : PTm n) :
    Γ ⊢[PRAAx] inst2 translationBody a (data q p u b) ≐ translate q a b := by
  let x := data q p u b
  have l : Γ ⊢[PRAAx] fstT x ≐ pairT q b := fst_pair _ _
  simp only [translationBody,inst2,subst_translate,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (translate (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst l).eqTrans (fst_pair _ _),.eqRefl a,(congrSnd l).eqTrans (snd_pair _ _)] using [subst_translate]

theorem translated_sample_at (q p u b a : PTm n) :
    Γ ⊢[PRAAx] inst2 (mappedBody sampleBody translationBody) a (data q p u b) ≐
      augmentedSample q p u (translate q a b) := by
  rw [inst2_mappedBody]
  exact (congrInst2 sampleBody (translation_body_at q p u b a) (.eqRefl _)).eqTrans (sample_body_at q p u b _)

/-- The full augmented fold reads back as the literal retained column. -/
theorem augmented_sum (q p u b : PTm n) :
    Γ ⊢[PRAAx] sum sampleBody (succ (count q)) (data q p u b) ≐ characterColumn q p u := by
  let x := data q p u b
  let P := naturalPoint (eqb (gcd u q) one)
  have initial : Γ ⊢[PRAAx] sum sampleBody (count q) x ≐ sum columnBody (count q) (columnData q p u) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded sampleBody columnBody (count q) x (columnData q p u) ?_
    ipra_enter [ha] using [x, subst_data, subst_count]
    have sc := shift_columnData q p u
    simp only [Syn.shift] at sc
    rw [sc]
    exact (sample_body_at _ _ _ _ _).eqTrans ((augmented_sample_retained _ _ _ _ ha).eqTrans
      (column_body_at _ _ _ _).eqSymm)
  have last : Γ ⊢[PRAAx] inst2 sampleBody (count q) x ≐ P :=
    (sample_body_at q p u b (count q)).eqTrans (augmented_sample_principal q p u)
  exact (GaussianRationalFiniteSum.sum_succ sampleBody (count q) x).eqTrans ((qadd_congr initial last).eqTrans (qadd_commutative _ _))

private theorem translation_range (q p u b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b (succ (count q))) :
    Γ ⊢[PRAAx] boundedRange translationBody (succ (count q)) (data q p u b) := by
  ipra_enter [ha] with [hq, hb] using [boundedRange, subst_count, subst_data]
  exact lt_congr (translation_body_at _ _ _ _ _).eqSymm (.eqRefl _)
    (translate_at _ _ _ (rem one _) hq ha hb (rem_lt' (Common.pos_of_two_le hq) one)).andE₁

private theorem translation_injection (q p u b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b (succ (count q))) :
    Γ ⊢[PRAAx] injective translationBody (succ (count q)) (data q p u b) := by
  ipra_enter [ha, hc, he] with [hq, hb] using [subst_inst2, subst_count, subst_data]
  exact translate_injective _ _ _ _ hq ha hc hb
    ((translation_body_at _ _ _ _ _).eqSymm.eqTrans (he.eqTrans (translation_body_at _ _ _ _ _)))

/-- Exact reindexing of the original column by multiplying by any live
augmented character. -/
theorem column_reindex (q p u b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b (succ (count q))) :
    Γ ⊢[PRAAx] sum (mappedBody sampleBody translationBody) (succ (count q)) (data q p u b) ≐ characterColumn q p u :=
  (sum_of_injection translationBody sampleBody (succ (count q)) (data q p u b) (translation_range q p u b hq hb)
    (translation_injection q p u b hq hb)).eqTrans (augmented_sum q p u b)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnReindex
