import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentChoice

/-!
# The explicit mesh of height `U` for caps of radius `1/16`

`VerticalSegmentChoice` chooses the constants of the margin floor for a mesh of height `U` with
the radius `1/8` of the caps (`Dc = 8`): `jj = 2·(U·(G₀+1))`, `S = 2·t·(G₀+1)`,
`512·(U·(M′·D·2^jj)) ≤ t`. In the fine position format the caps have the radius `1/16`
(`Dc = 16`); the second-order loss per step is `8·Dc²·M′·(1/S)²`, four times larger, and the
half-radius condition `2·Dc·A ≤ E` is `32 ≤ S`. The same choice with

    `2048·(U·(M′·D·2^jj)) ≤ t`

gives:

* `fine_factor`: `512·X ≤ t` from `2048·X ≤ t` (so `RealSegmentChoice.choice_factor_positive`,
  `choice_mesh_positive`, `choice_rate`, `choice_half_rate` and
  `VerticalSegmentChoice.tall_steps` apply unchanged);
* `fine_step_size`: `32 ≤ S`;
* `fine_tall_loss`: `Nm·8·(16·16·M′)·(1·1)·D·2·2^jj ≤ a·S²` for `Nm ≤ U·S`.

All statements are inequalities between terms, for arbitrary terms in an arbitrary context.
Not proved here (explicit hypotheses): `S = 2·t·(G₀+1)`, the lower bound of `t`, `Nm ≤ U·S`,
`1 ≤ a`, `1 ≤ X`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionChoice

open_ipra
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- `512·X ≤ t` from `2048·X ≤ t`. -/
theorem fine_factor (X t : PTm n) (ht : Γ ⊢[PRAAx] le (num 2048*X) t) :
    Γ ⊢[PRAAx] le (num 512*X) t := by
  ipra_le sl ht + 1536 * 𝔞 X

/-- `32 ≤ S`. -/
theorem fine_step_size (G0 S X t : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (hX : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] le (num 2048*X) t) :
    Γ ⊢[PRAAx] le (num 32) S := by
  ipra_le 2 * sl ht * (𝔞 G0 + 1) + 4096 * sl hX * (𝔞 G0 + 1) + 4096 * 𝔞 G0 + 4064 with natEq eS

/-- The second-order losses over `Nm ≤ U·S` steps with caps of radius `1/16` are at most half of
the first-order margin. -/
theorem fine_tall_loss (G0 S M' D a Nm t T U : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (ha : Γ ⊢[PRAAx] le one a) (hNm : Γ ⊢[PRAAx] le Nm (U*S))
    (ht : Γ ⊢[PRAAx] le (num 2048*(U*(M'*D*T))) t) :
    Γ ⊢[PRAAx] le (Nm*(num 8*(num 16*num 16*M')*(one*one))*D*(two*T)) (a*(S*S)) := by
  have eS' := natEq eS
  ipra_le sl ha * 𝔞 S * 𝔞 S + 𝔞 S * 2 * 𝔞 t * 𝔞 G0 + 2 * 𝔞 S * sl ht +
    4096 * sl hNm * 𝔞 M' * 𝔞 D * 𝔞 T with 𝔞 S * eS'

#print axioms fine_factor
#print axioms fine_step_size
#print axioms fine_tall_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinePositionChoice
