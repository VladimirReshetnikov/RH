import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCatalog

/-! The accepted word count is exactly the number of leaders.
The two directions use different facts: existence of a word for
each leader, and uniqueness of the word at any accepted root. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (evaluation valid generator subst_valid subst_generator)
open Totient (totBody inst2_tot phi)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H g : PTm n}

theorem word_le (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g) :
    let m := WordField.size p d
    let z := WordField.args p d H g
    Γ ⊢[PRAAx] le (count evaluation (pw p d) m z) (population p m d) := by
  dsimp only
  refine le_trans ?_ (image_le catalog (pw p d) _ (args p (WordField.size p d) d (WordField.args p d H g)))
  unfold count SpreadSingular.size Foundations.FilteredEnumeration.rank
  refine sum_le_params _ _ _ _ _ ?_
  ipra_enter [hw] with [h,hg] using
    [subst_valid,subst_generator,WordField.subst_args,WordField.subst_size,subst_population,subst_args]
  rw [inst2_sgB,inst2_sgB]
  ipra_scope w sh Δ shifting [p,d,H,g]
  ipra_cases (eq_or_ne (inst2 (rootTest evaluation) w
    (pairT (WordField.size p' d') (WordField.args p' d' H' g'))) zero) as [no,yes] with [h,hg,hw]
  · exact le_congr (sg_of_zero no).eqSymm (.eqRefl _) (zero_le _)
  · have hit := catalog_hit h hg (.andI hw yes)
    exact le_congr (sg_of_ne yes).eqSymm (sg_of_ne (SpreadSingular.nz_of_one hit)).eqSymm (le_refl _)

theorem word_count (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g) :
    let m := WordField.size p d
    let z := WordField.args p d H g
    Γ ⊢[PRAAx] phi m ≐ d * count evaluation (pw p d) m z := by
  have e := realizes_of_descent h hg (field_descent h g)
  have l := population_le _ _ _ _ _ _ (WordField.cardinality h) h.andE₂.andE₁ e
  exact (population_exact _ _ (WordField.base h) h.andE₂.andE₁).eqTrans
    (congrMul (.eqRefl _) (le_antisymm l (word_le h hg)))

#print axioms word_le
#print axioms word_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
