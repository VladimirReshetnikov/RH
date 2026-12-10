import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentChoice

/-!
# An explicit mesh of height `U` for which the margin decays by a fixed factor

`RealSegmentChoice` chooses the constants of `RealSegmentMargin.character_margin_floor` for at
most `S` steps of size `1/S` (a segment of length at most one). A vertical segment has height
`U` (at most `U·S` steps). With the step `1/S` (`A = 1`, `E = S`), the radius `1/8` of the caps
(`Dc = 8`), the one-sided bound `G₀/S` of `Re (h·root sum)` (`Gn = G₀`, `Gd = S`), `M′` the cap
of the product, `a/D` the start margin, choose

    `jj = 2·(U·(G₀ + 1))`,   `S = 2·t·(G₀ + 1)`   with   `512·(U·(M′·D·2^jj)) ≤ t`.

Then, for `Nm ≤ U·S` steps:

* `tall_steps`: `Nm ≤ t·jj`;
* `tall_loss`: `Nm·8·(8·8·M′)·(1·1)·D·2·2^jj ≤ a·S²`;
* `tall_factor_positive`: `1 ≤ U·X` from `1 ≤ U`, `1 ≤ X`.

The two inequalities of the rate (`RealSegmentChoice.choice_rate`, `choice_half_rate`) do not
involve the number of steps and are used unchanged. So the margin at every mesh point is at
least `a/(D·2·4^(U·(G₀+1)))`: it decays with the height `U` and with the bound `G₀`, and not with
the mesh.

All statements are inequalities between terms, for arbitrary terms in an arbitrary context.
Not proved here (explicit hypotheses): `S = 2·t·(G₀+1)`, the lower bound of `t`, `Nm ≤ U·S`,
`1 ≤ a`, `1 ≤ U`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentChoice

open_ipra
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- `1 ≤ U·X`. -/
theorem tall_factor_positive (U X : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (hX : Γ ⊢[PRAAx] le one X) : Γ ⊢[PRAAx] le one (U*X) :=
  Common.one_le_mul _ _ hU hX

/-- `Nm ≤ t·jj` for `jj = 2·(U·(G₀+1))` and `Nm ≤ U·S`. -/
theorem tall_steps (G0 S t Nm U : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (hNm : Γ ⊢[PRAAx] le Nm (U*S)) : Γ ⊢[PRAAx] le Nm (t*(two*(U*succ G0))) := by
  have eS' := natEq eS
  ipra_le sl hNm with 𝔞 U * eS'

/-- The second-order losses over `Nm ≤ U·S` steps are at most half of the first-order margin. -/
theorem tall_loss (G0 S M' D a Nm t T U : PTm n) (eS : Γ ⊢[PRAAx] S ≐ two*(t*succ G0))
    (ha : Γ ⊢[PRAAx] le one a) (hNm : Γ ⊢[PRAAx] le Nm (U*S))
    (ht : Γ ⊢[PRAAx] le (num 512*(U*(M'*D*T))) t) :
    Γ ⊢[PRAAx] le (Nm*(num 8*(num 8*num 8*M')*(one*one))*D*(two*T)) (a*(S*S)) := by
  have eS' := natEq eS
  ipra_le sl ha * 𝔞 S * 𝔞 S + 𝔞 S * 2 * 𝔞 t * 𝔞 G0 + 2 * 𝔞 S * sl ht +
    1024 * sl hNm * 𝔞 M' * 𝔞 D * 𝔞 T with 𝔞 S * eS'

#print axioms tall_steps
#print axioms tall_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSegmentChoice
