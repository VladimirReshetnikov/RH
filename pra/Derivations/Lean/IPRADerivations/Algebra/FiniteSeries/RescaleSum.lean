import IPRADerivations.Algebra.FiniteSeries.WordRescale
import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous

/-! # Distribute a coefficient rescaling over sums

On a homogeneous series only one power of the coefficient
appears, regardless of the number of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_rescale_zero (q F R S d L z : PTm n) :
    let Z := jetZero q F (wordLength d L)
    Γ ⊢[PRAAx] wordRescale q F R S d L z Z ≐ Z := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_wordRescale,subst_wordLength,subst_jetZero]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at _ _ _ _ hi)).eqTrans (empty_product _ _ _ _ _)

theorem word_rescale_add (q F R S d L z A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordRescale q F R S d L z (jetAdd q F N A B) ≐
      jetAdd q F N (wordRescale q F R S d L z A) (wordRescale q F R S d L z B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_wordRescale,subst_wordLength,subst_jetAdd]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans (sum_congr _ _
    (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm)

theorem word_rescale_sum (f g : PTm 2) (q F R S d L z t x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      wordRescale (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift d) (Syn.shift L)
        (Syn.shift z) (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordRescale q F R S d L z (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  dsimp only
  ipra_induct_upto t using [subst_wordRescale,subst_wordLength,subst_jetSum]
  · ipra_rw [jet_sum_zero f,jet_sum_zero g] using [subst_wordRescale]
    exact word_rescale_zero _ _ _ _ _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_wordRescale,subst_wordLength,subst_jetSum]
    ipra_rw [jet_sum_succ f,jet_sum_succ g] using [subst_wordRescale]
    exact (word_rescale_add _ _ _ _ _ _ _ _ _ hq).eqTrans
      (jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi))

theorem word_rescale_homogeneous (q F R S d L z a A : PTm n)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L a A) :
    Γ ⊢[PRAAx] wordRescale q F R S d L z A ≐
      jetAct q F R S (wordLength d L) (coeffPower q F R S z a) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom] using [subst_wordHomogeneous,subst_wordRescale,
    subst_wordLength,subst_coeffPower,subst_jetAct]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  ipra_scope i sh Δ shifting [d,L,a]
  ipra_cases (eq_or_ne (quo i (wordBlock d' L')) a') as [hit,off] with [hom,hi]
  · ipra_rw [hit] using [subst_coeffMul,subst_coeffPower]
  · have nil := word_homogeneous_at _ _ _ _ _ _ _ hom hi off
    ipra_rw [nil,empty_product,empty_product] using [subst_coeffMul]

#print axioms word_rescale_zero
#print axioms word_rescale_add
#print axioms word_rescale_sum
#print axioms word_rescale_homogeneous

end LeanProofs.IPRA.Algebra.FiniteSeries
