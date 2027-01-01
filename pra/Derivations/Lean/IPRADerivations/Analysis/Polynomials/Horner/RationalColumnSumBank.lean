import IPRADerivations.Analysis.Polynomials.Horner.RationalColumnSum
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # A list of sums of polynomial columns

Each input index retains its position. The output at that index has
N rows of m coefficients whenever m is positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.Table (scalarShape subst_scalarShape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def bankBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  sumColumns (entry (fstT a) (var 0)) (sndT a) (fstT b) (sndT b)

def sumBank (L P N m : PTm n) :=
  sequence bankBody (length L) (pairT (pairT L P) (pairT N m))

ipra_subst sumBank [subst_length]

theorem sumBank_length (L P N m : PTm n) :
    Γ ⊢[PRAAx] length (sumBank L P N m) ≐ length L := sequence_length _ _ _

theorem sumBank_at (L P N m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] entry (sumBank L P N m) i ≐ sumColumns (entry L i) P N m := by
  ipra_seq hi [bankBody,subst_sumColumns,subst_entry]

theorem sumBank_shape_at (L P N m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] scalarShape (entry (sumBank L P N m) i) N m := by
  ipra_rw [sumBank_at L P N m i hi] using [subst_scalarShape]
  refine .andI (sumColumns_length _ _ _ _) ?_
  ipra_enter [hl] with [hm] using [subst_length,subst_entry,subst_sumColumns]
  exact sumColumns_width _ _ hm hl

theorem sumBank_shape (L P N m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length L)) ⟶
      scalarShape (entry (Syn.shift (sumBank L P N m)) (var 0)) (Syn.shift N) (Syn.shift m)) := by
  ipra_enter [hi] with [hm] using [subst_length,subst_sumBank]
  exact sumBank_shape_at _ _ _ _ _ hm hi

#print axioms subst_sumBank
#print axioms sumBank_length
#print axioms sumBank_at
#print axioms sumBank_shape_at
#print axioms sumBank_shape

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
