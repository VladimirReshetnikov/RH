import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarLine

/-! # Reading an invariant quotient from a section

Let HJ = I and P = JH. The relation P Z P = P Z makes the
compressed operator H Z J into a quotient action on the image of H.
A scalar multiple of the compression gives a scaled action. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m t H J Z r D Y : PTm n}

def compression (Q m t H Z J : PTm n) :=
  mul Q m t m (mul Q m t t H Z) J

ipra_subst compression [subst_mul]

def quotientStable (Q m t H J Z : PTm n) :=
  let P := mul Q t m t J H
  mul Q t t t (mul Q t t t P Z) P ≐ mul Q t t t P Z

ipra_subst quotientStable [subst_mul]

theorem compression_action (hq : Γ ⊢[PRAAx] le two Q) (hh : Γ ⊢[PRAAx] lt H (size Q m t))
    (sect : Γ ⊢[PRAAx] mul Q m t m H J ≐ unit Q m)
    (stable : Γ ⊢[PRAAx] quotientStable Q m t H J Z) :
    Γ ⊢[PRAAx] mul Q m m t (compression Q m t H Z J) H ≐ mul Q m t t H Z := by
  have h := le_trans Common.one_le_two hq
  let P := mul Q t m t J H
  have e : Γ ⊢[PRAAx] mul Q m t t H P ≐ H :=
    ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ sect (.eqRefl _),unit_mul hq hh]
  have f : Γ ⊢[PRAAx] mul Q m t t H (mul Q t t t P Z) ≐ mul Q m t t H Z :=
    ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ e (.eqRefl _)]
  exact ipra_chain [mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ f.eqSymm (.eqRefl _),
    mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ (.eqRefl _) stable,f]

theorem scaled_compression_action (hq : Γ ⊢[PRAAx] le two Q) (hh : Γ ⊢[PRAAx] lt H (size Q m t))
    (sect : Γ ⊢[PRAAx] mul Q m t m H J ≐ unit Q m)
    (stable : Γ ⊢[PRAAx] quotientStable Q m t H J Z)
    (read : Γ ⊢[PRAAx] mul Q m m m (scalarMatrix Q m D) Y ≐
      mul Q m m m (scalarMatrix Q m r) (compression Q m t H Z J)) :
    Γ ⊢[PRAAx] mul Q m m t (mul Q m m m (scalarMatrix Q m D) Y) H ≐
      mul Q m t t H (mul Q t t t (scalarMatrix Q t r) Z) := by
  have h := le_trans Common.one_le_two hq
  exact ipra_chain [mul_eq _ _ _ _ read (.eqRefl _),mul_assoc _ _ _ _ _ _ _ h,
    mul_eq _ _ _ _ (.eqRefl _) (compression_action hq hh sect stable),
    ← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ (scalarMatrix_slide_any r hq) (.eqRefl _),
    mul_assoc _ _ _ _ _ _ _ h]

#print axioms compression_action
#print axioms scaled_compression_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
