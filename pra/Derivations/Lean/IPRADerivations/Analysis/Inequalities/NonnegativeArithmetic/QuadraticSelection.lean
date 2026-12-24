import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalSquareEnvelope
import IPRADerivations.Foundations.GeneratedModels.HistogramProductMajorant

/-! # Removing factors with quadratically large denominators

Write p = b(i)+2 and q = g(i)+2. For omitted factors require q ≥ p,
and q ≥ p² when b(i) ≥ B. If each base appears at most d times,
the omitted product of q/(q−1) is at most (B+2)^d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ReciprocalSquareProduct

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_imp_iff mem_neg_iff)
open ModelCompleteness (PRAModel)
open NaturalHistogram (boundedCopies)
open WeightedSelection (selected factor base factor_le weight)

variable {M : PRAModel} {x : M.V} {g b W : PTm 2} {N J y z B d : PTm 1}

def admissible (M : PRAModel) (x : M.V) (B i j : PTm 1) : Prop :=
  le i j ∈ theory M x ∧ (le B i ∈ theory M x →
    le (succ (succ i) * succ (succ i)) (succ (succ j)) ∈ theory M x)

theorem full_le (copies : boundedCopies M x b N J z d)
    (missing : ∀ i, lt i J ∈ theory M x → ¬ selected M x W i y →
      admissible M x B (inst2 b i z) (inst2 g i y)) :
    le (weight g zero J y) (pw (succ (succ B)) d * weight g W J y) ∈ theory M x := by
  refine copies.majorant (A := envelope) (B := divisor) (u := B)
    (fun i _ => by ipra_derive []; exact divisor_pos i B)
    (fun i _ => by ipra_derive []; exact envelope_ge i B)
    (by ipra_derive []; exact envelope_bound N B) ?_
  intro i hi
  by_cases kept : selected M x W i y
  · ipra_derive [e := factor_le (F := zero) g (fun _ => kept)]
    exact Common.mul_le_mul e (envelope_ge _ _)
  obtain ⟨low,large⟩ := missing i hi kept
  simp only [factor,base,inst2,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_eqb]
  ipra_derive [low,big := mem_imp_iff.mpr large,miss := mem_neg_iff.mpr kept]
  refine le_congr (congrMul ?_ (.eqRefl _)) (congrMul ?_ (.eqRefl _)) (row_bound low big)
  · exact ((congrAdd (.eqRefl (succ (inst2 g i y))) (eqb_of_eq (Prf.eqRefl zero))).eqTrans
      (succ_eq_add_one _).eqSymm).eqSymm
  · exact ((congrAdd (.eqRefl (succ (inst2 g i y))) (eqb_of_ne miss)).eqTrans (add_zero _)).eqSymm

#print axioms full_le

end LeanProofs.IPRA.Analysis.ReciprocalSquareProduct
