import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompression

/-! # Transporting the quotient to a different local basis

A map U between the two presentations of the quotient only needs
a right inverse up to a scalar. Allow this scalar to absorb the
precision lost by the basis change. -/

set_option autoImplicit false
set_option maxHeartbeats 765000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m t H J U V Z X Y c : PTm n}

theorem section_compose (hq : Γ ⊢[PRAAx] le two Q)
    (sect : Γ ⊢[PRAAx] mul Q m t m H J ≐ unit Q m)
    (pair : Γ ⊢[PRAAx] mul Q m m m U V ≐ scalarMatrix Q m c) :
    Γ ⊢[PRAAx] mul Q m t m (mul Q m m t U H) (mul Q t m m J V) ≐ scalarMatrix Q m c := by
  have h := le_trans Common.one_le_two hq
  have a : Γ ⊢[PRAAx] mul Q m t m H (mul Q t m m J V) ≐ mul Q m m m (unit Q m) V :=
    ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ sect (.eqRefl _)]
  have e : Γ ⊢[PRAAx] mul Q m m m U (unit Q m) ≐ mul Q m m m (unit Q m) U :=
    ipra_chain [← unit_mul hq (mul_lt _ _ _ _ _ h),← mul_assoc _ _ _ _ _ _ _ h,
      mul_unit hq (mul_lt _ _ _ _ _ h)]
  exact ipra_chain [mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ (.eqRefl _) a,
    ← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ e (.eqRefl _),mul_assoc _ _ _ _ _ _ _ h,
    unit_mul hq (mul_lt _ _ _ _ _ h),pair]

theorem compression_transport (r : PTm n) (hq : Γ ⊢[PRAAx] le two Q)
    (hh : Γ ⊢[PRAAx] lt H (size Q m t)) (sect : Γ ⊢[PRAAx] mul Q m t m H J ≐ unit Q m)
    (stable : Γ ⊢[PRAAx] quotientStable Q m t H J Z)
    (read : Γ ⊢[PRAAx] mul Q m m m Y U ≐
      mul Q m m m U (mul Q m m m (scalarMatrix Q m r) (compression Q m t H Z J))) :
    Γ ⊢[PRAAx] mul Q m m t Y (mul Q m m t U H) ≐
      mul Q m t t (mul Q m m t U H) (mul Q t t t (scalarMatrix Q t r) Z) := by
  have h := le_trans Common.one_le_two hq
  have e := scaled_compression_action (D := r) (r := r) hq hh sect stable
    (.eqRefl (mul Q m m m (scalarMatrix Q m r) (compression Q m t H Z J)))
  exact ipra_chain [← mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ read (.eqRefl _),
    mul_assoc _ _ _ _ _ _ _ h,mul_eq _ _ _ _ (.eqRefl _) e,← mul_assoc _ _ _ _ _ _ _ h]

#print axioms section_compose
#print axioms compression_transport

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
