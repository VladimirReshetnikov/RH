import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Fraction representatives of rational vector entries

At any index below the dimension, sums, negation and natural scaling
can keep a chosen common denominator. Only the sum needs positivity
of that denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRepresentatives

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (minusOne negative_minus_multiply)
open RationalArithmetic (represents subst_represents)
open RationalRepresentations (scalar_congr scalar_add_same represents_multiply represents_negative)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i X Y c C D : PTm n} {a b : ZT n}

abbrev coeff (X i : PTm n) (a : ZT n) (D : PTm n) := represents (entry X i) a D
ipra_subst coeff [subst_represents,subst_entry]

theorem entry_of_eq (h : Γ ⊢[PRAAx] X ≐ Y) (hx : Γ ⊢[PRAAx] coeff X i a D) :
    Γ ⊢[PRAAx] coeff Y i a D :=
  scalar_congr (entry_congr h (.eqRefl i)) (ZT.derive rfl) (.eqRefl D) hx

theorem entry_add (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] coeff X i a D) (hy : Γ ⊢[PRAAx] coeff Y i b D) :
    Γ ⊢[PRAAx] coeff (rationalAdd N X Y) i (a+b) D :=
  scalar_congr (rational_add_at N X Y i hi).eqSymm (ZT.derive rfl) (.eqRefl D)
    (scalar_add_same _ _ _ _ _ hd hx hy)

theorem entry_neg (hi : Γ ⊢[PRAAx] lt i N) (hx : Γ ⊢[PRAAx] coeff X i a D) :
    Γ ⊢[PRAAx] coeff (rationalScale N minusOne X) i (-a) D :=
  scalar_congr ((negative_minus_multiply (entry X i)).eqTrans
    (rational_scale_at N minusOne X i hi).eqSymm) (ZT.derive rfl) (.eqRefl D)
    (represents_negative _ _ _ hx)

theorem entry_scale (hi : Γ ⊢[PRAAx] lt i N) (hc : Γ ⊢[PRAAx] represents c a C)
    (hx : Γ ⊢[PRAAx] coeff X i b D) :
    Γ ⊢[PRAAx] coeff (rationalScale N c X) i (a*b) (C*D) :=
  scalar_congr (rational_scale_at N c X i hi).eqSymm (ZT.derive rfl) (.eqRefl (C*D))
    (represents_multiply _ _ _ _ _ _ hc hx)

theorem entry_nat_scale (k : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hx : Γ ⊢[PRAAx] coeff X i a D) :
    Γ ⊢[PRAAx] coeff (rationalScale N (natCode k) X) i (ZT.ofNat k * a) D :=
  scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul D) (entry_scale hi (natCode_represents k) hx)

#print axioms entry_of_eq
#print axioms entry_add
#print axioms entry_neg
#print axioms entry_scale
#print axioms entry_nat_scale

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRepresentatives
