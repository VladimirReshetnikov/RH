import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.RewriteTactics

/-! # Scaled mesh gain transfer and level-balance elimination

General nonnegative arithmetic inequalities used to transfer a scaled
comparison between a selected mesh and the original observations, and
to eliminate a shared balance term against a slack bound and a price
inequality. All statements hold in arbitrary context length `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.ScaledGainTransferBounds

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer a scaled comparison between the selected mesh observations
`(gp, gn)` and the original observations `(T, W)` with error budget `w`
at a cost of one third of a loss unit. -/
theorem scaled_mesh_gain_transfer_iff
    (J S V F H K b r C m U R X Y gp gn E e T W w : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (loss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e) ⋏
      le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E)) :
    ((Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) →
        (Γ ⊢[PRAAx] le (num 3 * r * T) (num 3 * r * W + num 3 * R + r * w))) ∧
      ((Γ ⊢[PRAAx] le (num 3 * r * T + r * w) (num 3 * r * W + num 3 * R)) →
        (Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R))) := by
  constructor
  · intro price
    ipra_rw [ht, hw, loss]
    apply Common.mul_cancel_le positive
    ipra_le 𝔞 (num 3 * V) * sl price + 𝔞 (num 3 * r * C * m * U * J * S) * sl mesh.andE₁ +
      𝔞 (r * C * J * S) * sl paid with
      𝔞 (num 3 * V * r * m) * (𝔞 gp - 𝔞 gn) * natEq scale
  · intro scalar
    ipra_rw [ht, hw, loss] at scalar
    apply Common.mul_cancel_le (Common.one_le_mul (num 3) V (Common.one_le_succ two) hV)
    ipra_le 𝔞 (J * S * V * F) * sl scalar + 𝔞 (num 3 * r * C * m * U * J * S) * sl mesh.andE₂ +
      𝔞 (r * C * J * S) * sl paid with
      𝔞 (num 3 * V * r * m) * (𝔞 gn - 𝔞 gp) * natEq scale

theorem scaled_mesh_gain_transfer_forward
    (J S V F H K b r C m U R X Y gp gn E e T W w : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (loss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e) ⋏
      le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) :
    Γ ⊢[PRAAx] le (num 3 * r * T) (num 3 * r * W + num 3 * R + r * w) :=
  (scaled_mesh_gain_transfer_iff J S V F H K b r C m U R X Y gp gn E e T W w
    hV positive scale ht hw loss mesh paid).1 price

theorem scaled_mesh_gain_transfer_backward
    (J S V F H K b r C m U R X Y gp gn E e T W w : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (loss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e) ⋏
      le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E))
    (scalar : Γ ⊢[PRAAx] le (num 3 * r * T + r * w) (num 3 * r * W + num 3 * R)) :
    Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R) :=
  (scaled_mesh_gain_transfer_iff J S V F H K b r C m U R X Y gp gn E e T W w
    hV positive scale ht hw loss mesh paid).2 scalar

/-- Eliminate a shared `β * f * A` term from a scaled level-balance identity
against a slack bound `room` and a signed comparison `price`. -/
theorem scaled_level_balance_upper
    (α β q Z S c m H R E b gp gn a P X d f A F K r U : PTm n)
    (pos : Γ ⊢[PRAAx] le one (q * Z))
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (balance : Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R + E * m * b * gp ≐
      q * Z * (S * c * E * a * P + E * m * X) + E * m * b * gn + E * S * a * Z * (m * d + β * f * A))
    (room : Γ ⊢[PRAAx] le R (f * E * a * (α * F + β * A)))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + q * Z * S * F * U)) :
    Γ ⊢[PRAAx] le (K * r * (S * c * E * a * P + E * m * X))
      (K * r * S * c * (m * H + α * E * a * F) + E * S * F * U) := by
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 (K * r * S * Z) * sl room + 𝔞 E * sl price + 𝔞 (K * r * E * S * a * Z * m * d)
    with 𝔞 (K * r) * natEq balance - 𝔞 (K * r * S * Z * α * E * a * F) * natEq count

/-- Specialization of `scaled_level_balance_upper` to `(α, β) = (4, 32)`. -/
theorem scaled_level_balance_upper_32
    (q Z S c m H R E b gp gn a P X d f A F K r U : PTm n)
    (pos : Γ ⊢[PRAAx] le one (q * Z))
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (balance : Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R + E * m * b * gp ≐
      q * Z * (S * c * E * a * P + E * m * X) + E * m * b * gn + E * S * a * Z * (m * d + num 32 * f * A))
    (room : Γ ⊢[PRAAx] le R (f * E * a * (num 4 * F + num 32 * A)))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + q * Z * S * F * U)) :
    Γ ⊢[PRAAx] le (K * r * (S * c * E * a * P + E * m * X))
      (K * r * S * c * (m * H + num 4 * E * a * F) + E * S * F * U) :=
  scaled_level_balance_upper (num 4) (num 32) q Z S c m H R E b gp gn a P X d f A F K r U
    pos count balance room price

#print axioms scaled_mesh_gain_transfer_iff
#print axioms scaled_mesh_gain_transfer_forward
#print axioms scaled_mesh_gain_transfer_backward
#print axioms scaled_level_balance_upper
#print axioms scaled_level_balance_upper_32

end LeanProofs.IPRA.Analysis.ScaledGainTransferBounds
