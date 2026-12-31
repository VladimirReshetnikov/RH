import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationModel
import IPRADerivations.Core.Permutation
import IPRADerivations.Foundations.FiniteLargestFiber
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Counting a fiber after permuting its indices

If the permutation and its inverse both preserve equality of labels,
the permutation carries the whole fiber at i onto the fiber at its
image. The labels themselves need no bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count count_at classBody class_body_at)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalPermutationSum (range_at inverse_at)

def respectsFibers (M : PRAModel) (z : M.V) (F p : PTm 2) (N y w : PTm 1) : Prop :=
  ∀ i j, lt i N ∈ theory M z → lt j N ∈ theory M z →
    (inst2 F i y ≐ inst2 F j y) ∈ theory M z →
    (inst2 F (inst2 p i w) y ≐ inst2 F (inst2 p j w) y) ∈ theory M z

variable {M : PRAModel} {z : M.V} {F p q : PTm 2} {N y w i j : PTm 1}

theorem fiber_image_iff (perm : permutes p q N w ∈ theory M z)
    (fwd : respectsFibers M z F p N y w) (back : respectsFibers M z F q N y w)
    (hi : lt i N ∈ theory M z) (hj : lt j N ∈ theory M z) :
    (inst2 F (inst2 p i w) y ≐ inst2 F (inst2 p j w) y) ∈ theory M z ↔
      (inst2 F i y ≐ inst2 F j y) ∈ theory M z := by
  refine ⟨fun h => ?_, fwd i j hi hj⟩
  have a := ipra_fact [perm,hi] => range_at p N w i perm.andE₁ hi
  have b := ipra_fact [perm,hj] => range_at p N w j perm.andE₁ hj
  ipra_derive [perm,hi,hj,e := back _ _ a b h]
  have inv := perm.andE₂.andE₂.andE₁
  exact (congrInst2 F (inverse_at p q N w i inv hi) (.eqRefl y)).eqSymm.eqTrans
    (e.eqTrans (congrInst2 F (inverse_at p q N w j inv hj) (.eqRefl y)))

theorem count_fiber_image (perm : permutes p q N w ∈ theory M z)
    (fwd : respectsFibers M z F p N y w) (back : respectsFibers M z F q N y w)
    (hi : lt i N ∈ theory M z) :
    (count F N y (inst2 F i y) ≐ count F N y (inst2 F (inst2 p i w) y)) ∈ theory M z := by
  let u := inst2 F i y
  let v := inst2 F (inst2 p i w) y
  have parts : ∀ j, lt j N ∈ theory M z →
      (inst2 (classBody F) (inst2 p j w) (pairT v y) ≐
        inst2 (classBody F) j (pairT u y)) ∈ theory M z := by
    intro j hj
    ipra_derive [e := mem_iff_iff.mpr (fiber_image_iff perm fwd back hj hi)]
    refine (class_body_at F _ v y).eqTrans (Prf.eqTrans ?_ (class_body_at F j u y).eqSymm)
    exact Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE (e.wk.wk.iffMpr Prf.hyp0)))) e.andE₁
  ipra_derive [total := sum_natural_model perm parts]
  exact (count_at F N y u).eqTrans (total.eqSymm.eqTrans (count_at F N y v).eqSymm)

#print axioms fiber_image_iff
#print axioms count_fiber_image

end LeanProofs.IPRA.Analysis.RationalPermutationSum
