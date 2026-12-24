import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceRecurrence
import IPRADerivations.Foundations.SignedTupleSum

/-! # Signed sums of products of affine terms

The order-zero sum has R terms, each with d factors. The coefficients
may have either sign. Extra constant factors allow lower degrees too.
Evaluate every order using the same signed sum program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open RowVariation (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def summand (A B C : ZT 2) (d j i r y : PTm n) :=
  entry C r y * D A B d d j i (pairT r y)

ipra_subst summand [subst_entry,subst_D,ZT.subst_mul,subst_pairT]

def terms (A B C : ZT 2) : ZB :=
  ZB.bundle (summand A B C (var 1) (var 2) (var 3) (var 0) (var 4) : ZT 5)

def parameters (d j i y : PTm n) := pairT d (pairT j (pairT i y))

ipra_subst parameters [subst_pairT]

theorem term_at (A B C : ZT 2) (d j i r y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((terms A B C).val r (parameters d j i y))
      (summand A B C d j i r y) := by
  have h := ZB.bundle_at (Γ := Γ)
    (summand A B C (var 1) (var 2) (var 3) (var 0) (var 4) : ZT 5) r ![d,j,i,y]
  rw [subst_summand] at h
  exact h

def total (A B C : ZT 2) (d R j i y : PTm n) :=
  (terms A B C).sum R (parameters d j i y)

ipra_subst total [ZB.subst_sum,subst_parameters]

#print axioms term_at
#print axioms subst_total

end LeanProofs.IPRA.Analysis.AffineDifference
