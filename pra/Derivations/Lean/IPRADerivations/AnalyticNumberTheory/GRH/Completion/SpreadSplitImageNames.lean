import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageInjective

/-! Number the retained elements by rank and give them bounded
names for the pigeonhole argument. At ranks outside the list,
the selector has no specification and the final reduction is
needed to keep the name in range. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def total (K : PTm 2) (z : PTm n) := size K (groupSize z) z

def pickAt (K : PTm 2) (z i : PTm n) := sel K i (groupSize z) z

def label (K : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let z := sndT (var 1)
  rem (code K s z (pickAt K z (var 0))) (room K s z)

ipra_subst total
ipra_subst pickAt [sel,wit]

theorem picked (K : PTm 2) (z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (total K z)) :
    Γ ⊢[PRAAx] live K z (pickAt K z i) ⋏ size K (pickAt K z i) z ≐ i := by
  ipra_obtain ⟨small,pass,rank⟩ := sel_spec K hi
  exact .andI (.andI small pass) rank

theorem label_at (K : PTm 2) (s z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (label K) i (pairT s z) ≐ rem (code K s z (pickAt K z i)) (room K s z) := by
  ipra_eval [label,subst_code,subst_pickAt,subst_room]

theorem labels_bounded (K : PTm 2) (s z : PTm n)
    (pos : Γ ⊢[PRAAx] le one (room K s z)) :
    Γ ⊢[PRAAx] Permutation.rangeAll (label K) (room K s z) (pairT s z) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [pos] using [subst_room]
  exact lt_congr (label_at _ _ _ _).eqSymm (.eqRefl _) (rem_lt _ _ pos)

theorem valid_label (K : PTm 2) (s z i : PTm n)
    (pos : Γ ⊢[PRAAx] le one (width z)) (hi : Γ ⊢[PRAAx] lt i (total K z)) :
    Γ ⊢[PRAAx] inst2 (label K) i (pairT s z) ≐ code K s z (pickAt K z i) := by
  have fit := code_bound K s z _ pos (picked _ _ _ hi).andE₁
  exact (label_at _ _ _ _).eqTrans (Division.div_mod_of_lt
    (Foundations.MixedRadix.pos_of_lt fit) fit).andE₂

theorem distinct_labels (K : PTm 2) (p N s V d u i j : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let z := source p N s V d u
    (Γ ⊢[PRAAx] lt i (total K z)) → (Γ ⊢[PRAAx] lt j (total K z)) →
    (Γ ⊢[PRAAx] inst2 (label K) i (pairT s z) ≐ inst2 (label K) j (pairT s z)) →
    (Γ ⊢[PRAAx] i ≐ j) := by
  intro z hi hj e
  have pos := width_pos p N s V d u f.andE₁
  have a := picked _ _ _ hi
  have b := picked _ _ _ hj
  have same := (valid_label _ s _ _ pos hi).eqSymm.eqTrans (e.eqTrans (valid_label _ s _ _ pos hj))
  have eq := injective _ _ _ _ _ _ _ _ _ f a.andE₁ b.andE₁ same
  exact a.andE₂.eqSymm.eqTrans ((congrAp2 (sumF (sgB K)) eq (.eqRefl _)).eqTrans b.andE₂)

#print axioms labels_bounded
#print axioms distinct_labels

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
