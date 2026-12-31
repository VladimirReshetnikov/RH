import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationParts
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Reindexing finite sums at a model point

All named indices below the bound suffice for the summand comparison.
The permutation and the two families may have different parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationSum

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {a : M.V} {f g p q : PTm 2} {N x y z : PTm 1}

theorem reindexes_model
    (h : ∀ i, lt i N ∈ theory M a → (inst2 f (inst2 p i z) x ≐ inst2 g i y) ∈ theory M a) :
    reindexes f g p N x y z ∈ theory M a :=
  TermHull.bounded M a
    (inst2 f (inst2 p (var 0) (Syn.shift z)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))
    trivial N (by
      simpa only [Fm.subst_eq,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h)

theorem sum_natural_model (perm : permutes p q N z ∈ theory M a)
    (h : ∀ i, lt i N ∈ theory M a → (inst2 f (inst2 p i z) x ≐ inst2 g i y) ∈ theory M a) :
    (ap2 (sumF f) N x ≐ ap2 (sumF g) N y) ∈ theory M a := by
  ipra_derive [perm,r := reindexes_model h]
  exact sum_natural perm r

theorem sum_model (perm : permutes p q N z ∈ theory M a)
    (h : ∀ i, lt i N ∈ theory M a → (inst2 f (inst2 p i z) x ≐ inst2 g i y) ∈ theory M a) :
    (RationalFiniteSum.sum f N x ≐ RationalFiniteSum.sum g N y) ∈ theory M a := by
  ipra_derive [perm,r := reindexes_model h]
  exact sum_eq perm r

theorem sum_signed_model {F G : ZB} (perm : permutes p q N z ∈ theory M a)
    (h : ∀ i, lt i N ∈ theory M a → ZT.eq (F.val (inst2 p i z) x) (G.val i y) ∈ theory M a) :
    ZT.eq (F.sum N x) (G.sum N y) ∈ theory M a := by
  have terms := TermHull.bounded M a
    (ZT.eq (F.val (inst2 p (var 0) (Syn.shift z)) (Syn.shift x)) (G.val (var 0) (Syn.shift y)))
    trivial N (by
      simp only [ZT.subst_eq,ZB.subst_val,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      exact h)
  ipra_derive [perm,terms]
  exact sum_signed perm terms

#print axioms reindexes_model
#print axioms sum_natural_model
#print axioms sum_model
#print axioms sum_signed_model

end LeanProofs.IPRA.Analysis.RationalPermutationSum
