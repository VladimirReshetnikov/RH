import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # General mesh-scale transfer and level-slack elimination algebra

Pure `Foundations/` natural-number algebra extracted and generalized from
`TerminalRateClassTransfer.cancel` / `scalar_of_test` and
`TerminalRateClassChange.eliminate`:
1. `mesh_scale_transfer_forward`, `mesh_scale_transfer_reverse`,
   `mesh_scale_transfer_iff`, and `mesh_scale_transfer_three_iff`.
2. `scalar_near_bound_of_mesh_price` and `scalar_ten_loss_of_mesh_price`.
3. `level_slack_base_log_elimination`.
4. `class_upper_of_scalar_near_bound` composing the reverse mesh transfer
   with base-logarithm level-slack elimination.

Zero `Analysis/` or `AnalyticNumberTheory/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.MeshScaleTransfer

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Forward transfer from a mesh-level signed comparison to the original scalar
comparison, generalized to arbitrary arity `n` and error multiplier `k_err`. -/
theorem mesh_scale_transfer_forward
    (J S V F H K b r C m U R X Y gp gn E e T W w k_err : PTm n)
    (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh_fwd : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e))
    (paid : Γ ⊢[PRAAx] le (k_err * (m * U) * e) (V * F * E))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) :
    Γ ⊢[PRAAx] le (k_err * r * T) (k_err * r * W + k_err * R + r * w) := by
  ipra_rw [ht, hw, hloss]
  apply Common.mul_cancel_le positive
  ipra_le 𝔞 (k_err * V) * sl price + 𝔞 (k_err * r * C * m * U * J * S) * sl mesh_fwd +
    𝔞 (r * C * J * S) * sl paid with
    𝔞 (k_err * V * r * m) * (𝔞 gp - 𝔞 gn) * natEq scale

/-- Reverse transfer from a scalar near bound to the mesh-level signed comparison,
generalized to arbitrary arity `n` and error multiplier `k_err`. -/
theorem mesh_scale_transfer_reverse
    (J S V F H K b r C m U R X Y gp gn E e T W w k_err : PTm n)
    (hk : Γ ⊢[PRAAx] le one k_err) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh_rev : Γ ⊢[PRAAx] le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (k_err * (m * U) * e) (V * F * E))
    (scalar : Γ ⊢[PRAAx] le (k_err * r * T + r * w) (k_err * r * W + k_err * R)) :
    Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R) := by
  ipra_rw [ht, hw, hloss] at scalar
  apply Common.mul_cancel_le (Common.one_le_mul k_err V hk hV)
  ipra_le 𝔞 (J * S * V * F) * sl scalar + 𝔞 (k_err * r * C * m * U * J * S) * sl mesh_rev +
    𝔞 (r * C * J * S) * sl paid with
    𝔞 (k_err * V * r * m) * (𝔞 gn - 𝔞 gp) * natEq scale

/-- Two-way mesh-scale transfer between the signed test and the original scalar
comparison at arbitrary error multiplier `k_err`. -/
theorem mesh_scale_transfer_iff
    (J S V F H K b r C m U R X Y gp gn E e T W w k_err : PTm n)
    (hk : Γ ⊢[PRAAx] le one k_err) (hV : Γ ⊢[PRAAx] le one V)
    (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e) ⋏
      le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (k_err * (m * U) * e) (V * F * E)) :
    ((Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) →
        (Γ ⊢[PRAAx] le (k_err * r * T) (k_err * r * W + k_err * R + r * w))) ∧
      ((Γ ⊢[PRAAx] le (k_err * r * T + r * w) (k_err * r * W + k_err * R)) →
        (Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R))) :=
  ⟨mesh_scale_transfer_forward J S V F H K b r C m U R X Y gp gn E e T W w k_err
      positive scale ht hw hloss mesh.andE₁ paid,
   mesh_scale_transfer_reverse J S V F H K b r C m U R X Y gp gn E e T W w k_err
      hk hV scale ht hw hloss mesh.andE₂ paid⟩

/-- Specialization of `mesh_scale_transfer_iff` to `k_err = num 3`
(matching `TerminalRateClassTransfer.cancel`). -/
theorem mesh_scale_transfer_three_iff
    (J S V F H K b r C m U R X Y gp gn E e T W w : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e) ⋏
      le (V * F * Y + V * H * gp) (V * F * X + V * H * gn + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E)) :
    ((Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) →
        (Γ ⊢[PRAAx] le (num 3 * r * T) (num 3 * r * W + num 3 * R + r * w))) ∧
      ((Γ ⊢[PRAAx] le (num 3 * r * T + r * w) (num 3 * r * W + num 3 * R)) →
        (Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R))) :=
  mesh_scale_transfer_iff J S V F H K b r C m U R X Y gp gn E e T W w (num 3)
    (Common.one_le_succ two) hV positive scale ht hw hloss mesh paid

/-- Derive `T ≤ W + (c_slack + 1) * w` from a mesh-level signed test with room
`R ≤ c_slack * (r * w)` at arbitrary scale `r ≥ 1`. -/
theorem scalar_near_bound_of_mesh_price
    (J S V F H K b r C m U R X Y gp gn E e T W w c_slack : PTm n)
    (hr : Γ ⊢[PRAAx] le one r)
    (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh_fwd : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E))
    (hR : Γ ⊢[PRAAx] le R (c_slack * (r * w)))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + J * S * F * R)) :
    Γ ⊢[PRAAx] le T (W + (c_slack + one) * w) := by
  have fwd := mesh_scale_transfer_forward J S V F H K b r C m U R X Y gp gn E e T W w (num 3)
    positive scale ht hw hloss mesh_fwd paid price
  apply Common.mul_cancel_le (Common.one_le_mul (num 3) r (Common.one_le_succ two) hr)
  ipra_le sl fwd + 3 * sl hR + 2 * 𝔞 (r * w)

/-- Specialization of `scalar_near_bound_of_mesh_price` to `r = 1`, `R = 9 * w`,
concluding `T ≤ W + 10 * w` (matching `TerminalRateClassTransfer.scalar_of_test`). -/
theorem scalar_ten_loss_of_mesh_price
    (J S V F H K b C m U X Y gp gn E e T W w : PTm n)
    (positive : Γ ⊢[PRAAx] le one (J * S * V * F))
    (scale : Γ ⊢[PRAAx] K * b ≐ H * J * S * C * U)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U) * X)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U) * Y)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E)
    (mesh_fwd : Γ ⊢[PRAAx] le (V * F * X + V * H * gn) (V * F * Y + V * H * gp + e))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U) * e) (V * F * E))
    (price : Γ ⊢[PRAAx] le (K * one * m * b * gp) (K * one * m * b * gn + J * S * F * (num 9 * w))) :
    Γ ⊢[PRAAx] le T (W + num 10 * w) := by
  have h := scalar_near_bound_of_mesh_price J S V F H K b one C m U (num 9 * w)
    X Y gp gn E e T W w (num 9) (le_refl one) positive scale ht hw hloss mesh_fwd paid
    (by ipra_le!) price
  ipra_le sl h

/-- Level-slack and base-logarithm cancellation algebra, generalizing
`TerminalRateClassChange.eliminate` to arbitrary arity `n` and arbitrary constants
`c_near`, `c_base`. -/
theorem level_slack_base_log_elimination
    (q Z S c m H R_slack E b gp gn a P_log X d f A_log F K r U c_near c_base : PTm n)
    (pos : Γ ⊢[PRAAx] le one (q * Z))
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (balance : Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R_slack + E * m * b * gp ≐
      q * Z * (S * c * E * a * P_log + E * m * X) + E * m * b * gn +
        E * S * a * Z * (m * d + c_base * f * A_log))
    (room : Γ ⊢[PRAAx] le R_slack (f * E * a * (c_near * F + c_base * A_log)))
    (price : Γ ⊢[PRAAx] le (K * r * m * b * gp) (K * r * m * b * gn + q * Z * S * F * U)) :
    Γ ⊢[PRAAx] le (K * r * (S * c * E * a * P_log + E * m * X))
      (K * r * S * c * (m * H + c_near * E * a * F) + E * S * F * U) := by
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 (K * r * S * Z) * sl room + 𝔞 E * sl price + 𝔞 (K * r * E * S * a * Z * m * d)
    with 𝔞 (K * r) * natEq balance - 𝔞 (K * r * S * Z * c_near * E * a * F) * natEq count

/-- Composition of reverse mesh-scale transfer (`k_err = 3`, `J = q * Z`) with
base-logarithm level-slack elimination (`c_near = 4`, `c_base = 32`), going
directly from a mesh-free scalar near bound to the class-upper inequality. -/
theorem class_upper_of_scalar_near_bound
    (q Z S V F H_mesh K b r C m U_den X_amt Y_amt gp gn E_err e_err T W w : PTm n)
    (c H R_slack E a P_log X d f A_log U_allow : PTm n)
    (pos_qZ : Γ ⊢[PRAAx] le one (q * Z))
    (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] K * b ≐ H_mesh * (q * Z) * S * C * U_den)
    (ht : Γ ⊢[PRAAx] T ≐ C * (m * U_den) * X_amt)
    (hw : Γ ⊢[PRAAx] W ≐ C * (m * U_den) * Y_amt)
    (hloss : Γ ⊢[PRAAx] w ≐ C * E_err)
    (mesh_rev : Γ ⊢[PRAAx] le (V * F * Y_amt + V * H_mesh * gp)
      (V * F * X_amt + V * H_mesh * gn + e_err))
    (paid : Γ ⊢[PRAAx] le (num 3 * (m * U_den) * e_err) (V * F * E_err))
    (count : Γ ⊢[PRAAx] f ≐ c * q)
    (balance : Γ ⊢[PRAAx] q * Z * (S * c * m * H) + S * Z * R_slack + E * m * b * gp ≐
      q * Z * (S * c * E * a * P_log + E * m * X) + E * m * b * gn +
        E * S * a * Z * (m * d + num 32 * f * A_log))
    (room : Γ ⊢[PRAAx] le R_slack (f * E * a * (num 4 * F + num 32 * A_log)))
    (scalar : Γ ⊢[PRAAx] le (num 3 * r * T + r * w) (num 3 * r * W + num 3 * U_allow)) :
    Γ ⊢[PRAAx] le (K * r * (S * c * E * a * P_log + E * m * X))
      (K * r * S * c * (m * H + num 4 * E * a * F) + E * S * F * U_allow) := by
  have price := mesh_scale_transfer_reverse (q * Z) S V F H_mesh K b r C m U_den U_allow
    X_amt Y_amt gp gn E_err e_err T W w (num 3)
    (Common.one_le_succ two) hV scale ht hw hloss mesh_rev paid scalar
  exact level_slack_base_log_elimination q Z S c m H R_slack E b gp gn a P_log X d f A_log F
    K r U_allow (num 4) (num 32) pos_qZ count balance room price

#print axioms mesh_scale_transfer_forward
#print axioms mesh_scale_transfer_reverse
#print axioms mesh_scale_transfer_iff
#print axioms mesh_scale_transfer_three_iff
#print axioms scalar_near_bound_of_mesh_price
#print axioms scalar_ten_loss_of_mesh_price
#print axioms level_slack_base_log_elimination
#print axioms class_upper_of_scalar_near_bound

end LeanProofs.IPRA.Foundations.MeshScaleTransfer
