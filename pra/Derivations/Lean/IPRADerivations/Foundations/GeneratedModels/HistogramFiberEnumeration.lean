import IPRADerivations.Foundations.HistogramSupport
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # Counting a fiber from an injective enumeration

The enumeration may depend on the target row. Its range and image
are checked on named terms at a point of a PRA model. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open BoundedInverse (boundedInjective bounded_injective_at subst_boundedInjective)
open FamilyComposition (map_family_at)
open GeneratedModels (theory boundedInto_iff boundedInjective_iff mem_neg_iff)
open GeneratedModels.TermHull (bounded)
open ModelCompleteness (PRAModel)
open NaturalGram (dot terms_at)
open SingleIndexSums (sum_supported_at)

private theorem count_at_lift {k : ℕ} {Γ : List (Fm PTm k)} {g : PTm 2} {n v r i : PTm k}
    (inj : Γ ⊢[PRAAx] boundedInjective g n v)
    (hr : Γ ⊢[PRAAx] lt r n) (hit : Γ ⊢[PRAAx] inst2 g r v ≐ i) :
    Γ ⊢[PRAAx] count g n v i ≐ one := by
  refine (count_sum _ _ _ _).eqTrans
    ((sum_supported_at _ hr ?_).eqTrans ((indicator_at g i r v).eqTrans (eqb_of_eq hit)))
  ipra_enter [hs, ne] with [inj, hr, hit] using [subst_boundedInjective, subst_inst2, subst_pairT]
  refine (indicator_at _ _ _ _).eqTrans (eqb_of_ne ?_)
  ipra_enter [e] with [inj, hr, hs, hit, ne]
  exact ne.impE (bounded_injective_at _ _ _ _ _ inj hr hs (hit.eqTrans e.eqSymm))

theorem count_of_enumeration {M : PRAModel} {x : M.V} (h g : PTm 2) {I z j n v : PTm 1}
    (fit : ∀ r, lt r n ∈ theory M x → lt (inst2 g r v) I ∈ theory M x)
    (inj : ∀ r s, lt r n ∈ theory M x → lt s n ∈ theory M x →
      (inst2 g r v ≐ inst2 g s v) ∈ theory M x → (r ≐ s) ∈ theory M x)
    (fiber : ∀ i, lt i I ∈ theory M x →
      ((inst2 h i z ≐ j) ∈ theory M x ↔ ∃ r, lt r n ∈ theory M x ∧ (inst2 g r v ≐ i) ∈ theory M x)) :
    (count h I z j ≐ n) ∈ theory M x := by
  have row (i : PTm 1) (hi : lt i I ∈ theory M x) :
      (count g n v i ≐ eqb (inst2 h i z) j) ∈ theory M x := by
    by_cases hit : (inst2 h i z ≐ j) ∈ theory M x
    · obtain ⟨r, hr, e⟩ := (fiber i hi).mp hit
      ipra_derive [hit, hr, e, distinct := boundedInjective_iff.mpr inj]
      exact (count_at_lift distinct hr e).eqTrans (eqb_of_eq hit).eqSymm
    · have off (r : PTm 1) (hr : lt r n ∈ theory M x) :
          neg (inst2 g r v ≐ i) ∈ theory M x :=
        mem_neg_iff.mpr fun e => hit ((fiber i hi).mpr ⟨r, hr, e⟩)
      have absent := bounded M x (neg (inst2 g (var 0) (Syn.shift v) ≐ Syn.shift i))
        ⟨trivial, trivial⟩ n (by simpa only [subst_neg, Fm.subst_eq, subst_inst2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using off)
      ipra_derive [absent, miss := mem_neg_iff.mpr hit]
      ipra_rw [count_sum, eqb_of_ne miss]
      apply sum_zero_of_bounded
      refine .allImpI ?_
      rw [shift_pairT]
      exact (indicator_at _ _ _ _).eqTrans (eqb_of_ne absent.allImpOpen)
  have rows := bounded M x (count g (Syn.shift n) (Syn.shift v) (var 0) ≐
    eqb (inst2 h (var 0) (Syn.shift z)) (Syn.shift j)) trivial I (by
      simpa only [Fm.subst_eq, subst_count, subst_eqb, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using row)
  ipra_derive [rows, range := boundedInto_iff.mpr fit]
  refine (count_sum h I z j).eqTrans (Prf.eqTrans ?_ ((weighted_count one g I n zero v range).eqTrans ?_))
  · unfold dot
    apply sum_congr_bounded
    refine .allImpI ?_
    simp only [shift_pairT]
    ipra_rw [terms_at]
    rw [SumTactics.inst2_one]
    ipra_rw [one_mul]
    exact (indicator_at _ _ _ _).eqTrans rows.allImpOpen.eqSymm
  · refine (SumTactics.sum_const_of _ _ one _ ?_).eqTrans (Common.mul_one_right _)
    ipra_enter [_hr]
    ipra_scope r sh Δ shifting [v]
    have e := map_family_at (Γ := Δ) one g r zero v'
    rw [SumTactics.inst2_one] at e
    exact e

#print axioms count_of_enumeration

end LeanProofs.IPRA.Foundations.NaturalHistogram
