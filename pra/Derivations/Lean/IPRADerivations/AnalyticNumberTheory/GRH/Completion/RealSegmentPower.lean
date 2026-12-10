import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepClosedForm

/-!
# A lower bound of the closed-form margin that does not decay with the mesh

The closed-form margin of `MarginStepClosedForm` after `i` steps is

    `margin(i) = (a/D)·(1 − Gn/Gd)^i − i·8·Dc²·M·(A/E)²`.

If the one-sided bound per step is at most `1/(2t)` (`2·t·Gn ≤ Gd`) and the number of steps is at
most `t·j`, then `(1 − Gn/Gd)^i ≥ 2^(−j)` for every `i ≤ t·j`, whatever the size of `t`. This is
the finite form of `(1 − G₀/E)^E ≥ 4^(−G₀)`: the loss of the first-order term depends on the
product (bound per step)·(number of steps) only. Proved, for arbitrary terms in an arbitrary
context:

* `reverse_bernoulli`: `(u + g)^(m+1) ≤ u^m·(u + g) + m·g·(u + g)^m`, i.e.
  `(1 − x)^m ≥ 1 − m·x` for `x = g/(u + g)`, by quantifier-free induction on `m`;
* `half_power`: `(u + g)^m ≤ 2·u^m` if `2·m·g ≤ u + g`;
* `block_power`: `(u + g)^(m·j) ≤ 2^j·u^(m·j)`;
* `decay_lower`: `(u + g)^i ≤ 2^j·u^i` for every `i ≤ m·j` (`1 ≤ u`);
* `closed_margin_floor`: for `i ≤ Nm ≤ t·j`, `Gn < Gd`, `2·t·Gn ≤ Gd` and the second-order losses
  at most half of what is left of the first-order margin,
  `Nm·8·Dc²·M·A²·D·2·2^j ≤ a·E²`:

      `a·marginDen(i) ≤ marginNum(i)·D·2·2^j`,

  i.e. `margin(i) ≥ a/(D·2·2^j)` at every `i ≤ Nm`;
* `floor_lower`: hence `|v| ≥ marginNum(i)/marginDen(i)` gives `|v| ≥ a/(D·2·2^j)`.

Not proved here (explicit hypotheses): the four inequalities between the constants. No choice of
the mesh is made in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentPower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open JoinNoGoOrder (lower_mono)
open MarginStepClosedForm (marginNum marginDen margin_den_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### `(1 − x)^m ≥ 1 − m·x` -/

theorem reverse_bernoulli_base (u g : PTm n) :
    Γ ⊢[PRAAx] le (pw (u+g) (succ zero)) (pw u zero * (u+g) + zero * g * pw (u+g) zero) := by
  have e0 := natEq (pw_zero (Γ := Γ) u)
  have eQ0 := natEq (pw_zero (Γ := Γ) (u+g))
  have eQ1 := natEq (pw_succ (Γ := Γ) (u+g) zero)
  ipra_le 0 with (𝔞 u + 𝔞 g) * e0 - eQ1 - (𝔞 u + 𝔞 g) * eQ0

theorem reverse_bernoulli_step {u g m : PTm n}
    (ih : Γ ⊢[PRAAx] le (pw (u+g) (succ m)) (pw u m * (u+g) + m * g * pw (u+g) m)) :
    Γ ⊢[PRAAx] le (pw (u+g) (succ (succ m)))
      (pw u (succ m) * (u+g) + succ m * g * pw (u+g) (succ m)) := by
  have eP := natEq (pw_succ (Γ := Γ) u m)
  have eQ1 := natEq (pw_succ (Γ := Γ) (u+g) m)
  have eQ2 := natEq (pw_succ (Γ := Γ) (u+g) (succ m))
  ipra_le 𝔞 u * sl ih + 𝔞 m * 𝔞 g * 𝔞 g * 𝔞 (pw (u+g) m)
    with (𝔞 u + 𝔞 g) * eP - eQ2 + 𝔞 m * 𝔞 g * eQ1

/-- **The reverse Bernoulli inequality**, cleared of denominators:
`(u + g)^(m+1) ≤ u^m·(u + g) + m·g·(u + g)^m`. -/
theorem reverse_bernoulli (u g m : PTm n) :
    Γ ⊢[PRAAx] le (pw (u+g) (succ m)) (pw u m * (u+g) + m * g * pw (u+g) m) := by
  ipra_qfind_at m with
    (le (pw (Syn.shift u + Syn.shift g) (succ (var 0)))
      (pw (Syn.shift u) (var 0) * (Syn.shift u + Syn.shift g) +
        var 0 * Syn.shift g * pw (Syn.shift u + Syn.shift g) (var 0))) (le_QF _ _)
  · exact reverse_bernoulli_base u g
  · exact reverse_bernoulli_step Prf.hyp0

/-- `(u + g)^m ≤ 2·u^m` if `2·m·g ≤ u + g`. -/
theorem half_power (u g m : PTm n) (hd : Γ ⊢[PRAAx] le one (u+g))
    (hg : Γ ⊢[PRAAx] le (two*(m*g)) (u+g)) :
    Γ ⊢[PRAAx] le (pw (u+g) m) (two * pw u m) := by
  have rb := reverse_bernoulli (Γ := Γ) u g m
  have eQ := natEq (pw_succ (Γ := Γ) (u+g) m)
  have key : Γ ⊢[PRAAx] le ((u+g) * pw (u+g) m) ((u+g) * (two * pw u m)) := by
    ipra_le 2 * sl rb + 𝔞 (pw (u+g) m) * sl hg with 2 * eQ
  exact Common.mul_cancel_le hd key

/-- `(u + g)^(m·j) ≤ 2^j·u^(m·j)` if `2·m·g ≤ u + g`. -/
theorem block_power (u g m j : PTm n) (hd : Γ ⊢[PRAAx] le one (u+g))
    (hg : Γ ⊢[PRAAx] le (two*(m*g)) (u+g)) :
    Γ ⊢[PRAAx] le (pw (u+g) (m*j)) (pw two j * pw u (m*j)) :=
  le_congr (pw_pow (u+g) m j)
    ((pw_mul_bases two (pw u m) j).eqTrans (congrMul (.eqRefl _) (pw_pow u m j)))
    (pw_le_pw j (half_power u g m hd hg))

theorem decay_split (u g N i r T : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (eN : Γ ⊢[PRAAx] N ≐ i + r)
    (blk : Γ ⊢[PRAAx] le (pw (u+g) N) (T * pw u N)) :
    Γ ⊢[PRAAx] le (pw (u+g) i) (T * pw u i) := by
  have eA := natEq ((congrAp2 powF eN (.eqRefl (u+g))).eqTrans (pw_add (u+g) i r))
  have eB := natEq ((congrAp2 powF eN (.eqRefl u)).eqTrans (pw_add u i r))
  have mono : Γ ⊢[PRAAx] le (pw u r) (pw (u+g) r) := pw_le_pw r (le_add_right u g)
  have key : Γ ⊢[PRAAx] le (pw u r * pw (u+g) i) (pw u r * (T * pw u i)) := by
    ipra_le sl blk + 𝔞 (pw (u+g) i) * sl mono with eA - 𝔞 T * eB
  exact Common.mul_cancel_le (pw_one_le hu r) key

/-- **The powers do not decay below `2^(−j)` on `m·j` steps**: `(u + g)^i ≤ 2^j·u^i` for
`i ≤ m·j`, if `2·m·g ≤ u + g` and `1 ≤ u`. -/
theorem decay_lower (u g m j i : PTm n) (hu : Γ ⊢[PRAAx] le one u)
    (hg : Γ ⊢[PRAAx] le (two*(m*g)) (u+g)) (hi : Γ ⊢[PRAAx] le i (m*j)) :
    Γ ⊢[PRAAx] le (pw (u+g) i) (pw two j * pw u i) :=
  decay_split u g (m*j) i (monus (m*j) i) (pw two j) hu (eq_add_of_le hi)
    (block_power u g m j (le_trans hu (le_add_right u g)) hg)

/-! ### The closed-form margin -/

/-- **A floor of the closed-form margin along the mesh**: `margin(i) ≥ a/(D·2·2^j)` for every
`i ≤ Nm ≤ t·j`. -/
theorem closed_margin_floor (a D Gn Gd Dc A E M i Nm t j : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm) (hNm : Γ ⊢[PRAAx] le Nm (t*j)) (hE : Γ ⊢[PRAAx] le one E)
    (hlt : Γ ⊢[PRAAx] lt Gn Gd) (hG : Γ ⊢[PRAAx] le (two*(t*Gn)) Gd)
    (loss : Γ ⊢[PRAAx] le (Nm * (num 8*(Dc*Dc*M)*(A*A)) * D * (two * pw two j)) (a*(E*E))) :
    Γ ⊢[PRAAx] le (a * marginDen D Gd E i)
      (marginNum a D Gn Gd Dc A E M i * (D * (two * pw two j))) := by
  have hu : Γ ⊢[PRAAx] le one (monus Gd Gn * (E*E)) :=
    Common.one_le_mul _ _ (Common.one_le_monus_of_lt Gn Gd hlt) (Common.one_le_mul _ _ hE hE)
  have ebase : Γ ⊢[PRAAx] Gd*(E*E) ≐ monus Gd Gn*(E*E) + Gn*(E*E) :=
    (congrMul (eq_add_of_le (le_of_lt hlt)) (.eqRefl (E*E))).eqTrans (by ipra_ring)
  have hg : Γ ⊢[PRAAx] le (two*(t*(Gn*(E*E)))) (monus Gd Gn*(E*E) + Gn*(E*E)) :=
    le_congr (by ipra_ring) ebase (Common.mul_le_mul hG (le_refl (E*E)))
  have dl : Γ ⊢[PRAAx] le (pw (Gd*(E*E)) i) (pw two j * pw (monus Gd Gn*(E*E)) i) :=
    le_congr (congrAp2 powF (.eqRefl i) ebase.eqSymm) (.eqRefl _)
      (decay_lower (monus Gd Gn*(E*E)) (Gn*(E*E)) t j i hu hg (le_trans hi hNm))
  have hmon := Common.le_add_monus (Γ := Γ) (a * pw (monus Gd Gn * (E*E)) i * (E*E))
    (i * (num 8*(Dc*Dc*M)*(A*A)) * D * pw (Gd*(E*E)) i)
  unfold marginNum marginDen
  ipra_le 2 * 𝔞 a * 𝔞 D * 𝔞 E * 𝔞 E * sl dl +
    𝔞 D * 𝔞 (pw (Gd*(E*E)) i) *
      (sl loss + 8 * 𝔞 Dc * 𝔞 Dc * 𝔞 M * 𝔞 A * 𝔞 A * 𝔞 D * 2 * 𝔞 (pw two j) * sl hi) +
    𝔞 D * 2 * 𝔞 (pw two j) * sl hmon

/-- **The margin `a/(D·2·2^j)` from the closed-form margin.** -/
theorem floor_lower (v a D Gn Gd Dc A E M i Nm t j : PTm n)
    (hi : Γ ⊢[PRAAx] le i Nm) (hNm : Γ ⊢[PRAAx] le Nm (t*j)) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (hGd : Γ ⊢[PRAAx] le one Gd)
    (hlt : Γ ⊢[PRAAx] lt Gn Gd) (hG : Γ ⊢[PRAAx] le (two*(t*Gn)) Gd)
    (loss : Γ ⊢[PRAAx] le (Nm * (num 8*(Dc*Dc*M)*(A*A)) * D * (two * pw two j)) (a*(E*E)))
    (low : Γ ⊢[PRAAx] lower v (marginNum a D Gn Gd Dc A E M i) (marginDen D Gd E i)) :
    Γ ⊢[PRAAx] lower v a (D * (two * pw two j)) :=
  lower_mono v _ _ a (D * (two * pw two j)) (margin_den_positive D Gd E i hD hGd hE)
    (Common.one_le_mul _ _ hD
      (Common.one_le_mul _ _ Common.one_le_two (pw_one_le Common.one_le_two j)))
    low (closed_margin_floor a D Gn Gd Dc A E M i Nm t j hi hNm hE hlt hG loss)

#print axioms reverse_bernoulli
#print axioms decay_lower
#print axioms closed_margin_floor
#print axioms floor_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentPower
