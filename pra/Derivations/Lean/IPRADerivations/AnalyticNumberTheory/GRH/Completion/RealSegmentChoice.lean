import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentPower

/-!
# An explicit mesh for which the margin does not decay

`RealSegmentMargin.character_margin_floor` asks for inequalities between the constants of the
propagation. On the real segment the step is `1/S` (`A = 1`, `E = S`), the radius of the caps is
`1/8` (`Dc = 8`), and the one-sided bound of `Re (h·root sum)` is `G₀/S` (`Gn = G₀`, `Gd = S`:
the bound `G₀` of the root sum itself times the step). Let `Nc = count q + 1`, `M′ = M^Nc` the
cap of the product, `Ee/Ek` the distance of a table from the root sum of its split, and `a/D` the
start margin. Choose

    `jj = 2·(G₀ + 1)`,   `S = 2·t·(G₀ + 1)`   with   `512·M′·D·2^jj ≤ t`,

and let the precision of the splits satisfy `Nc·Ee ≤ Ek`. Then, for `Nm ≤ S` steps (a real
segment of length at most one):

* `choice_steps`: `Nm ≤ t·jj`;
* `choice_rate`: `1·(Nc·Ee)·S + G₀·(S·Ek) < S·Ek·S` (the transferred bound is below one);
* `choice_half_rate`: `2·t·(1·(Nc·Ee)·S + G₀·(S·Ek)) ≤ S·Ek·S` (it is at most `1/(2t)`);
* `choice_loss`: `Nm·8·(8·8·M′)·(1·1)·D·2·2^jj ≤ a·S²` (the second-order losses are at most half
  of the first-order margin);
* `choice_step_size`: `16 ≤ S`; `choice_mesh_positive`: `1 ≤ S`.

So the margin at every mesh point is at least `a/(D·2·4^(G₀+1))`
(`RealSegmentPower.closed_margin_floor` with `2^jj = 4^(G₀+1)`), whatever the stages.

All statements are inequalities between terms, for arbitrary terms in an arbitrary context.
Not proved here (explicit hypotheses): `S = 2·t·(G₀+1)`, the lower bound of `t`, `Nc·Ee ≤ Ek`,
`Nm ≤ S`, `1 ≤ a`, `1 ≤ Ek`, `1 ≤ M′·D·2^jj`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentChoice

open_ipra
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- `1 ≤ t` from the lower bound of `t`. -/
theorem choice_factor_positive (X t : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (ht : Γ ⊢[PRAAx] le (num 512*X) t) : Γ ⊢[PRAAx] le one t := by
  ipra_le sl ht + 512 * sl hX + 511

/-- `1 ≤ S`. -/
theorem choice_mesh_positive (G0 S t : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (ht1 : Γ ⊢[PRAAx] le one t) : Γ ⊢[PRAAx] le one S := by
  have eS' := natEq eS
  ipra_le 2 * sl ht1 * (𝔞 G0 + 1) + 2 * 𝔞 G0 + 1 with eS'

/-- `16 ≤ S`. -/
theorem choice_step_size (G0 S X t : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (hX : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] le (num 512*X) t) :
    Γ ⊢[PRAAx] le (num 16) S := by
  have eS' := natEq eS
  ipra_le 2 * sl ht * (𝔞 G0 + 1) + 1024 * sl hX * (𝔞 G0 + 1) + 1024 * 𝔞 G0 + 1008 with eS'

/-- `Nm ≤ t·jj` for `jj = 2·(G₀+1)`. -/
theorem choice_steps (G0 S t Nm : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (hNm : Γ ⊢[PRAAx] le Nm S) : Γ ⊢[PRAAx] le Nm (t*(two*succ G0)) := by
  have eS' := natEq eS
  ipra_le sl hNm with eS'

/-- The transferred one-sided bound is below one. -/
theorem choice_rate (G0 S Ek Ee Nc t : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (ht1 : Γ ⊢[PRAAx] le one t) (hEk : Γ ⊢[PRAAx] le one Ek)
    (hEkN : Γ ⊢[PRAAx] le (Nc*Ee) Ek) :
    Γ ⊢[PRAAx] lt (one*(Nc*Ee)*S+G0*(S*Ek)) (S*Ek*S) := by
  have eS' := natEq eS
  have hSE : Γ ⊢[PRAAx] le one (S*Ek) :=
    Common.one_le_mul _ _ (choice_mesh_positive G0 S t eS ht1) hEk
  show Γ ⊢[PRAAx] le (succ (one*(Nc*Ee)*S+G0*(S*Ek))) (S*Ek*S)
  ipra_le 𝔞 S * sl hEkN + 𝔞 S * 𝔞 Ek * (2 * sl ht1 * (𝔞 G0 + 1) + 𝔞 G0) + sl hSE
    with 𝔞 S * 𝔞 Ek * eS'

/-- The transferred one-sided bound is at most `1/(2t)`. -/
theorem choice_half_rate (G0 S Ek Ee Nc t : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (hEkN : Γ ⊢[PRAAx] le (Nc*Ee) Ek) :
    Γ ⊢[PRAAx] le (two*(t*(one*(Nc*Ee)*S+G0*(S*Ek)))) (S*Ek*S) := by
  have eS' := natEq eS
  ipra_le 2 * 𝔞 t * 𝔞 S * sl hEkN with 𝔞 S * 𝔞 Ek * eS'

/-- The second-order losses are at most half of the first-order margin. -/
theorem choice_loss (G0 S M' D a Nm t T : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (ha : Γ ⊢[PRAAx] le one a) (hNm : Γ ⊢[PRAAx] le Nm S)
    (ht : Γ ⊢[PRAAx] le (num 512*(M'*D*T)) t) :
    Γ ⊢[PRAAx] le (Nm*(num 8*(num 8*num 8*M')*(one*one))*D*(two*T)) (a*(S*S)) := by
  have eS' := natEq eS
  ipra_le sl ha * 𝔞 S * 𝔞 S + 𝔞 S * 2 * 𝔞 t * 𝔞 G0 + 2 * 𝔞 S * sl ht +
    1024 * sl hNm * 𝔞 M' * 𝔞 D * 𝔞 T with 𝔞 S * eS'

#print axioms choice_steps
#print axioms choice_rate
#print axioms choice_half_rate
#print axioms choice_loss
#print axioms choice_step_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentChoice
