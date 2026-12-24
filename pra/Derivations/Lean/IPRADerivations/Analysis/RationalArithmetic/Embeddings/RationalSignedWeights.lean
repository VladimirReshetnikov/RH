import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Core.Chain

/-! # Signed linear identities with a common rational weight

The rational operations normalize their outputs. The input weight can
be an arbitrary code, including an unreduced matrix entry. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalSignedInteger

open_ipra
open RationalAlgebra (add_congr multiply_congr multiply_add multiply_associative multiply_commutative)
open RationalArithmetic (add multiply)
open RationalIntegerNormalization (integerCode integerCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_add (a b : ZT n) (X : PTm n) :
    Γ ⊢[PRAAx] add (multiply (integerCode a) X) (multiply (integerCode b) X) ≐
      multiply (integerCode (a+b)) X :=
  ipra_chain [add_congr (multiply_commutative _ X) (multiply_commutative _ X),
    ← multiply_add X (integerCode a) (integerCode b), multiply_commutative X _,
    multiply_congr (code_add a b) (.eqRefl X)]

private theorem weighted_mul (a b : ZT n) (X : PTm n) :
    Γ ⊢[PRAAx] multiply (integerCode a) (multiply (integerCode b) X) ≐
      multiply (integerCode (a*b)) X :=
  ipra_chain [← multiply_associative (integerCode a) (integerCode b) X,
    multiply_congr (code_mul a b) (.eqRefl X)]

private theorem weighted_eq (X : PTm n) {a b c u : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq (a+c*b) u) :
    Γ ⊢[PRAAx] add (multiply (integerCode a) X)
      (multiply (integerCode c) (multiply (integerCode b) X)) ≐ multiply (integerCode u) X :=
  ipra_chain [add_congr (.eqRefl _) (weighted_mul c b X), weighted_add a (c*b) X,
    multiply_congr (integerCode_congr h) (.eqRefl X)]

theorem weighted_eq_mul (X : PTm n) {a b c k f : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq (a+c*b) (k*f)) :
    Γ ⊢[PRAAx] add (multiply (integerCode a) X)
      (multiply (integerCode c) (multiply (integerCode b) X)) ≐
      multiply (integerCode k) (multiply (integerCode f) X) :=
  (weighted_eq X h).eqTrans (weighted_mul k f X).eqSymm

theorem weighted_eq_add (X : PTm n) {a b c d e : ZT n}
    (h : Γ ⊢[PRAAx] ZT.eq (a+c*b) (d+e)) :
    Γ ⊢[PRAAx] add (multiply (integerCode a) X)
      (multiply (integerCode c) (multiply (integerCode b) X)) ≐
      add (multiply (integerCode d) X) (multiply (integerCode e) X) :=
  (weighted_eq X h).eqTrans (weighted_add d e X).eqSymm

#print axioms weighted_eq_mul
#print axioms weighted_eq_add

end LeanProofs.IPRA.Analysis.RationalSignedInteger
