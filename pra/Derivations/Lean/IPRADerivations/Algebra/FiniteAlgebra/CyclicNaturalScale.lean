import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Natural scalar multiplication in the cyclic ring

The scalar sum law holds for arbitrary iPRA terms. For a fixed numeral
it identifies the packed scaling operation with multiplication by the
corresponding natural number in the quotient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr)
open LeanProofs.IPRA.Analysis.RationalDivision (multiply_zero_left multiply_one_left)
open LeanProofs.IPRA.Analysis.RationalNaturalProducts (multiply_split_nat)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_congr subst_natCode)

open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ}

section
variable {Γ : List (Fm PTm n)}

theorem scale_nat_zero (d X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d (natCode zero) X ≐ rationalZero d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X] using [subst_rationalScale,subst_natCode,subst_rationalZero]
  exact ipra_chain [rational_scale_at d' (natCode zero) X' i hi, multiply_zero_left _,
    ← rational_zero_at d' i hi]

theorem scale_nat_one (d X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d (natCode one) X ≐ reduce d X := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,X] using [subst_rationalScale,subst_natCode,subst_reduce]
  exact ipra_chain [rational_scale_at d' (natCode one) X' i hi, multiply_one_left _,
    ← reduce_at X' hi]

theorem scale_nat_add (d a b X : PTm n) :
    Γ ⊢[PRAAx] rationalScale d (natCode (a+b)) X ≐
      rationalAdd d (rationalScale d (natCode a) X) (rationalScale d (natCode b) X) := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind i hi shifting [d,a,b,X] using [subst_rationalScale,subst_natCode,subst_rationalAdd]
  exact ipra_chain [
    rational_scale_at d' (natCode (a'+b')) X' i hi,
    multiply_split_nat _ a' b',
    ← add_congr (rational_scale_at d' (natCode a') X' i hi)
      (rational_scale_at d' (natCode b') X' i hi),
    ← rational_add_at d' _ _ i hi]

end

variable (Γ : List (Fm PTm n)) (d : PTm n)

theorem of_nat_scale (m : ℕ) (X : PTm n) :
    ofVector Γ d (rationalScale d (natCode (num m)) X) =
      (m : Carrier Γ d) * ofVector Γ d X := by
  induction m with
  | zero =>
    change ofVector Γ d (rationalScale d (natCode zero) X) = _
    rw [of_congr Γ d (scale_nat_zero d X),of_zero]
    ring
  | succ m ih =>
    have step : Γ ⊢[PRAAx] rationalScale d (natCode (num m.succ)) X ≐
        rationalScale d (natCode (num m + one)) X := by
      change Γ ⊢[PRAAx] rationalScale d (natCode (succ (num m))) X ≐
        rationalScale d (natCode (num m + succ zero)) X
      ipra_congr_app rationalScale [.eqRefl d,natCode_congr (succ_eq_add_one (Γ := Γ) (num m)),
        .eqRefl X] using [subst_rationalScale]
    rw [of_congr Γ d step, of_congr Γ d (scale_nat_add d (num m) one X), of_add, ih,
      of_congr Γ d (scale_nat_one d X), of_reduce, Nat.cast_succ]
    ring

theorem scale_num (m : ℕ) (X : Carrier Γ d) :
    scale Γ d (natCode (num m)) X = (m : Carrier Γ d) * X := by
  induction X using vector_ind Γ d
  exact of_nat_scale Γ d m _

#print axioms scale_nat_zero
#print axioms scale_nat_one
#print axioms scale_nat_add
#print axioms of_nat_scale
#print axioms scale_num

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
