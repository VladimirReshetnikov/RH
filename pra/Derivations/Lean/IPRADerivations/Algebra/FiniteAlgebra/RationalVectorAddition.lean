import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Core.BindTactic
import IPRADerivations.Core.Chain

/-! # Addition of packed rational vectors

Addition and scaling normalize every output entry. Consequently adding
zero to a raw vector recodes its entries, while the laws comparing two
packed outputs hold as literal code equalities. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr add_commutative add_associative minusOne subst_minusOne negative_minus_multiply)
open LeanProofs.IPRA.Analysis.RationalArithmetic (recode)
open LeanProofs.IPRA.Analysis.RationalDivision (subtract_self add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rational_add_comm (d X Y : PTm n) :
    Γ ⊢[PRAAx] rationalAdd d X Y ≐ rationalAdd d Y X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X,Y] using [subst_rationalAdd]
  exact ipra_chain [rational_add_at d' X' Y' i hi, add_commutative _ _,
    ← rational_add_at d' Y' X' i hi]

theorem rational_add_assoc (d X Y Z : PTm n) :
    Γ ⊢[PRAAx] rationalAdd d (rationalAdd d X Y) Z ≐ rationalAdd d X (rationalAdd d Y Z) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X,Y,Z] using [subst_rationalAdd]
  exact ipra_chain [
    rational_add_at d' _ Z' i hi,
    add_congr (rational_add_at d' X' Y' i hi) (.eqRefl _),
    add_associative _ _ _,
    ← add_congr (.eqRefl _) (rational_add_at d' Y' Z' i hi),
    ← rational_add_at d' X' _ i hi]

theorem rational_neg_add (d X : PTm n) :
    Γ ⊢[PRAAx] rationalAdd d (rationalScale d minusOne X) X ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X] using [subst_rationalAdd,subst_rationalScale,subst_minusOne,
    subst_rationalZero]
  exact ipra_chain [
    rational_add_at d' _ X' i hi,
    add_commutative _ _,
    add_congr (.eqRefl _) (rational_scale_at d' minusOne X' i hi),
    ← add_congr (.eqRefl _) (negative_minus_multiply (entry X' i)),
    subtract_self (entry X' i),
    ← rational_zero_at d' i hi]

theorem rational_add_zero_at (d X i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (rationalAdd d X (rationalZero d)) i ≐ recode (entry X i) :=
  ipra_chain [rational_add_at d X _ i hi, add_congr (.eqRefl _) (rational_zero_at d i hi),
    add_zero_right (entry X i)]

#print axioms rational_add_comm
#print axioms rational_add_assoc
#print axioms rational_neg_add
#print axioms rational_add_zero_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra
