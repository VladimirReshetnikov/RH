import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.Powers

/-! # Mesh cost for the integer product over a reciprocal window

For `D = X Y`, the product estimate compares `Y^D` to `X^D 2^τ` times
a product with total exponent `E`. At the original harmonic mesh
eight units of rounding per factor fit in the near allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exponent of the extra factor of two in the integer comparison. -/
def allowance (m Y a : PTm n) := m*Y*pw a (num 106)

private theorem mesh_cost (X Y φ M E τ : PTm n)
    (hxy : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] le one φ)
    (mesh : Γ ⊢[PRAAx] le (num 128*(succ Y*succ Y)) M)
    (mass : Γ ⊢[PRAAx] le E (two*φ*(succ Y*succ Y))) :
    Γ ⊢[PRAAx] le (num 8*(X*Y)+num 8*τ+num 8*E+num 8) (M*(φ+τ)) := by
  have h8 : Γ ⊢[PRAAx] le (num 8) M := by
    ipra_le sl mesh + 128*𝔞 (Y*Y) + 256*𝔞 Y + 120
  ipra_le 𝔞 φ*sl mesh + 8*sl mass + 8*𝔞 Y*sl hxy + 𝔞 τ*sl h8 +
    8*𝔞 (succ Y*succ Y)*sl hp + 104*𝔞 (φ*(succ Y*succ Y)) + 16*𝔞 Y

/-- `LX`, `LY`, and the weighted prime sum `S` have common denominator `F`. -/
theorem pay (X Y a m φ M E F LX LY S : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y)
    (ha : Γ ⊢[PRAAx] le (num 11) a) (rank : Γ ⊢[PRAAx] le (m*m) (num 4*X))
    (hp : Γ ⊢[PRAAx] le one φ)
    (mesh : Γ ⊢[PRAAx] le (num 128*(succ Y*succ Y)) M)
    (mass : Γ ⊢[PRAAx] le E (two*φ*(succ Y*succ Y)))
    (raw : let D := X*Y
      let τ := allowance m Y a
      Γ ⊢[PRAAx] le (M*(D*LY)) (M*(D*LX+S+τ*F)+(num 8*D+num 8*τ+num 8*E+num 8)*F)) :
    let D := X*Y
    Γ ⊢[PRAAx] le (m*D*LY+φ*D*F) (m*(D*LX+S)+φ*D*F*pw a (num 107)) := by
  intro D
  let τ := allowance m Y a
  let A := pw a (num 106)
  have hM := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 127))
    (Common.one_le_mul _ _ (Common.one_le_succ Y) (Common.one_le_succ Y))) mesh
  have cost := mesh_cost X Y φ M E τ hxy hp mesh mass
  have mid : Γ ⊢[PRAAx] le (D*LY) (D*LX+S+(two*τ+φ)*F) := by
    apply Common.mul_cancel_le hM
    ipra_le [D,τ] sl raw + 𝔞 F*sl cost
  have sm : Γ ⊢[PRAAx] le m (m*m) :=
    le_congr (.eqRefl _) (Common.pw_two m) (le_base_pw Common.one_le_two)
  have cap : Γ ⊢[PRAAx] le m (num 4*D) := by
    ipra_le [D] sl sm + sl rank + 4*𝔞 X*sl (le_trans hx hxy)
  have hA : Γ ⊢[PRAAx] le two A := le_trans (by ipra_le 9 + sl ha)
    (le_base_pw (Common.one_le_succ (num 105)))
  have unit : Γ ⊢[PRAAx] le (num 8*A+num 5*φ) (φ*pw a (num 107)) := by
    refine le_congr (.eqRefl _) (congrMul (.eqRefl φ) (pw_succ a (num 106)).eqSymm) ?_
    ipra_le [A] 𝔞 (φ*A)*sl ha + 8*𝔞 A*sl hp + 3*𝔞 φ*sl hA + 𝔞 φ
  have room : Γ ⊢[PRAAx] le (m*(two*τ+φ)+φ*D) (φ*D*pw a (num 107)) := by
    ipra_le [D,τ,allowance,A] 𝔞 D*sl unit + 2*𝔞 (Y*A)*sl rank + 𝔞 φ*sl cap
  ipra_le 𝔞 m*sl mid + 𝔞 F*sl room

#print axioms pay

end LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow
