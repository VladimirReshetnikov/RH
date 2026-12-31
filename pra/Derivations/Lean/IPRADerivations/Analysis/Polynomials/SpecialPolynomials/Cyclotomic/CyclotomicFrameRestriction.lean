import IPRADerivations.Algebra.QuadraticCongrRestriction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests

/-! # Restricting polynomial frame tests to a divisor

The matrix entries and the selected columns do not depend on the
modulus. Only the congruence on each entry needs to be restricted. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_columns_restrict (R A : QBody) (a b e : ZT n) (P U V x K d p : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K)
    (g : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns R A a b e P U V x d p :=
  .allImpI (.allImpI (QBody.congr_restrict _ _ _ _
    (Order.shift_one_le (Order.shift_one_le hk).wk).wk
    (Gcd.shift_dvd (Gcd.shift_dvd hd).wk).wk g.allImpOpen.allImpOpen))

theorem frame_tests_restrict (R A B D : QBody) (e f : ZT n) (T P U V x K d p : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K)
    (g : Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p) :
    Γ ⊢[PRAAx] frameTests R A B D e f T P U V x d p :=
  .andI (inverse_columns_restrict R A _ _ e P U V x K d p hk hd g.andE₁)
    (inverse_columns_restrict B D _ _ f P V U x K d p hk hd g.andE₂)

theorem inverse_columns_one (R A : QBody) (a b e : ZT n) (P U V x p : PTm n) :
    Γ ⊢[PRAAx] inverseColumns R A a b e P U V x one p := by
  unfold inverseColumns QBody.basisColumn
  ipra_enter [_hj,_hi] using [one]
  exact .andI ((remainder_one _).eqTrans (remainder_one _).eqSymm)
    ((remainder_one _).eqTrans (remainder_one _).eqSymm)

theorem frame_tests_trivial (R A B D : QBody) (e f : ZT n) (T P U V x K p : PTm n)
    (h : Γ ⊢[PRAAx] K ≐ one) :
    Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K p := by
  ipra_rw [h] using [subst_frameTests]
  exact .andI (inverse_columns_one R A _ _ e P U V x p)
    (inverse_columns_one B D _ _ f P V U x p)

#print axioms inverse_columns_restrict
#print axioms frame_tests_restrict
#print axioms inverse_columns_one
#print axioms frame_tests_trivial

end LeanProofs.IPRA.Analysis.CyclotomicFrame
