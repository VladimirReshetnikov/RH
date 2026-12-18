import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderTactics

/-! # Natural ceiling division in iPRA

`ceilDiv G D = quo (G + pred D) D` computes `⌈G / D⌉` for any positive
divisor `D ≥ 1` (definitionally identical to `SpreadSplit.Green.rounded G D`).
It satisfies `G ≤ D * ceilDiv G D < G + D`, agrees with exact division when
`G ≐ D * t`, and provides the Galois upper characterization
`le (ceilDiv G D) t ← le G (D * t)` together with monotonicity and boundary
evaluations at `0`, `1`, and `D`. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Foundations.CeilingDivision

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Natural ceiling quotient `⌈G / D⌉ = (G + (D − 1)) div D` for `D ≥ 1`. -/
def ceilDiv (G D : PTm n) : PTm n := quo (G + pred D) D

ipra_subst ceilDiv

theorem ceilDiv_congr {G₁ G₂ D₁ D₂ : PTm n}
    (hG : Γ ⊢[PRAAx] G₁ ≐ G₂) (hD : Γ ⊢[PRAAx] D₁ ≐ D₂) :
    Γ ⊢[PRAAx] ceilDiv G₁ D₁ ≐ ceilDiv G₂ D₂ :=
  congrAp2 quoF (congrAdd hG (congrPred hD)) hD

/-- `G ≤ D * ceilDiv G D` for `D ≥ 1`. -/
theorem ceilDiv_mul (G D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le G (D * ceilDiv G D) := by
  have e := Common.pos_of_one_le h
  have u := Division.lt_mul_succ_quo (x := G + pred D) e
  unfold ceilDiv
  ipra_le! with [u, mul_succ D (quo (G + pred D) D), e]

/-- `D * ceilDiv G D < G + D` for `D ≥ 1`. -/
theorem ceilDiv_lt_add (G D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (D * ceilDiv G D) (G + D) := by
  have e := Common.pos_of_one_le h
  have u := Division.mul_quo_le (x := G + pred D) e
  unfold ceilDiv
  ipra_le! with [u, e]

/-- Galois upper bound: `G ≤ D * t` implies `ceilDiv G D ≤ t` for `D ≥ 1`. -/
theorem ceilDiv_le_of_le_mul {G D t : PTm n}
    (h : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] le G (D * t)) :
    Γ ⊢[PRAAx] le (ceilDiv G D) t := by
  have a := Common.pos_of_one_le h
  refine Order.le_of_lt_succ (Division.quo_lt_of_lt_mul a ?_)
  ipra_le! with [hle, mul_succ D t, a]

/-- Strict lower bound: `D * t < G` implies `t < ceilDiv G D` for `D ≥ 1`. -/
theorem lt_ceilDiv_of_mul_lt {G D t : PTm n}
    (h : Γ ⊢[PRAAx] le one D) (hlt : Γ ⊢[PRAAx] lt (D * t) G) :
    Γ ⊢[PRAAx] lt t (ceilDiv G D) := by
  have hmul := lt_of_lt_of_le hlt (ceilDiv_mul G D h)
  refine .orE (lt_or_le t (ceilDiv G D)) Prf.hyp0 ?_
  exact le_lt_absurd _ (mul_le_mul_left D Prf.hyp0) hmul.wk

/-- Exact division: `G ≐ D * t` implies `ceilDiv G D ≐ t` for `D ≥ 1`. -/
theorem ceilDiv_exact (G D t : PTm n) (h : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] G ≐ D * t) : Γ ⊢[PRAAx] ceilDiv G D ≐ t :=
  le_antisymm
    (ceilDiv_le_of_le_mul h (le_congr e.eqSymm (.eqRefl _) (le_refl _)))
    (Common.mul_cancel_le h (le_congr e (.eqRefl _) (ceilDiv_mul G D h)))

/-- Factored denominator upper bound `G ≤ ceilDiv G (U * C) * U * F` when `1 ≤ C ≤ F`. -/
theorem ceilDiv_bound (G U F C : PTm n) (hu : Γ ⊢[PRAAx] le one U)
    (hc : Γ ⊢[PRAAx] le one C ⋏ le C F) :
    Γ ⊢[PRAAx] le G (ceilDiv G (U * C) * U * F) := by
  have h := ceilDiv_mul G (U * C) (Common.one_le_mul _ _ hu hc.andE₁)
  ipra_le sl h + 𝔞 (ceilDiv G (U * C)) * 𝔞 U * sl hc.andE₂

/-- `ceilDiv 0 D ≐ 0` for `D ≥ 1`. -/
theorem ceilDiv_zero_left (D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ceilDiv zero D ≐ zero :=
  ceilDiv_exact zero D zero h (mul_zero D).eqSymm

/-- `ceilDiv G 1 ≐ G`. -/
theorem ceilDiv_one_right (G : PTm n) :
    Γ ⊢[PRAAx] ceilDiv G one ≐ G :=
  ceilDiv_exact G one G (le_refl one) (one_mul G).eqSymm

/-- `ceilDiv D D ≐ 1` for `D ≥ 1`. -/
theorem ceilDiv_self (D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ceilDiv D D ≐ one :=
  ceilDiv_exact D D one h (Common.mul_one_right D).eqSymm

/-- `ceilDiv` is monotone in the dividend for `D ≥ 1`. -/
theorem ceilDiv_mono_left {G₁ G₂ D : PTm n}
    (h : Γ ⊢[PRAAx] le one D) (hle : Γ ⊢[PRAAx] le G₁ G₂) :
    Γ ⊢[PRAAx] le (ceilDiv G₁ D) (ceilDiv G₂ D) :=
  ceilDiv_le_of_le_mul h (le_trans hle (ceilDiv_mul G₂ D h))

/-- `ceilDiv G D ≥ 1` whenever `G ≥ 1` and `D ≥ 1`. -/
theorem ceilDiv_pos {G D : PTm n}
    (hG : Γ ⊢[PRAAx] le one G) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (ceilDiv G D) :=
  lt_ceilDiv_of_mul_lt hD (lt_congr (mul_zero D).eqSymm (.eqRefl G) hG)

#print axioms ceilDiv_congr
#print axioms ceilDiv_mul
#print axioms ceilDiv_lt_add
#print axioms ceilDiv_le_of_le_mul
#print axioms lt_ceilDiv_of_mul_lt
#print axioms ceilDiv_exact
#print axioms ceilDiv_bound
#print axioms ceilDiv_zero_left
#print axioms ceilDiv_one_right
#print axioms ceilDiv_self
#print axioms ceilDiv_mono_left
#print axioms ceilDiv_pos

end LeanProofs.IPRA.Foundations.CeilingDivision
