import IPRADerivations.Algebra.FiniteAlgebra.CyclicAssociativity
import IPRADerivations.Algebra.FiniteAlgebra.RationalVectorAddition
import IPRADerivations.Algebra.FiniteAlgebra.RationalVectorDistributivity

/-! # Canonical representatives of rational cyclic vectors

Multiplication by the basis vector at zero repacks the input and
normalizes its entries. Addition and multiplication already produce
canonical vectors, independently of the input representations. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (recode add_guard)
open RationalDivision (recode_eq_of_rationalEq rationalEq_of_eq)
open RationalNormalForm (normalize_fixed_point)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {d i : PTm n}

def times (d X Y : PTm n) := rationalProduct (cyclicTensor d) d X Y
ipra_subst times [subst_rationalProduct,subst_cyclicTensor]

def reduce (d X : PTm n) := times d (rationalBasis d zero) X
ipra_subst reduce [subst_times,subst_rationalBasis]

theorem reduce_at (X : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (reduce d X) i ≐ recode (entry X i) := by
  have hd := le_trans (Common.one_le_succ i) hi
  have ix := (congrAp2 remF (zero_add i) (.eqRefl d)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hd) hi).andE₂
  exact (entry_congr (.eqRefl _) ix.eqSymm).eqTrans (cyclic_basis_rotation d zero X i hd hi)

theorem reduce_product (T d X Y : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalProduct T d X Y) ≐ rationalProduct T d X Y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind i hi shifting [T,d,X,Y] using [subst_reduce,subst_rationalProduct]
  have read := rational_product_at T' d' X' Y' i hi
  exact ipra_chain [reduce_at _ hi, recode_eq_of_rationalEq (rationalEq_of_eq read),
    normalize_fixed_point _ (RationalFiniteSum.sum_well_formed _ _ _), ← read]

theorem reduce_add (d X Y : PTm n) :
    Γ ⊢[PRAAx] reduce d (rationalAdd d X Y) ≐ rationalAdd d X Y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X,Y] using [subst_reduce,subst_rationalAdd]
  have read := rational_add_at d' X' Y' i hi
  exact ipra_chain [reduce_at _ hi, recode_eq_of_rationalEq (rationalEq_of_eq read),
    normalize_fixed_point _ (add_guard _ _), ← read]

theorem reduce_twice (d X : PTm n) :
    Γ ⊢[PRAAx] reduce d (reduce d X) ≐ reduce d X :=
  reduce_product _ _ _ _

theorem add_zero (d X : PTm n) :
    Γ ⊢[PRAAx] rationalAdd d X (rationalZero d) ≐ reduce d X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X] using [subst_reduce,subst_rationalAdd,subst_rationalZero]
  exact (rational_add_zero_at d' X' i hi).eqTrans (reduce_at X' hi).eqSymm

theorem reduce_times (d X Y : PTm n) :
    Γ ⊢[PRAAx] reduce d (times d X Y) ≐ times d (reduce d X) (reduce d Y) :=
  ipra_chain [cyclic_product_left_comm d (rationalBasis d zero) X Y,
    ← reduce_product (cyclicTensor d) d X (reduce d Y),
    ← cyclic_product_assoc d (rationalBasis d zero) X (reduce d Y)]

#print axioms reduce_at
#print axioms reduce_product
#print axioms reduce_add
#print axioms reduce_twice
#print axioms add_zero
#print axioms reduce_times

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
