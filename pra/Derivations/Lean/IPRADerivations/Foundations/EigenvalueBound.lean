import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.Core.SumReflect

/-!
# The eigenvalue bound in every dimension (`ipra_presentations_to_witnesses`, `lem:integer-eigenvalue`)

Packet: `foundations/ipra_presentations_to_witnesses`, lemma `lem:integer-eigenvalue`, second
part: with `R(A) = max_j ∑_i |A_ij|`, "choose the first index `j` attaining `W = max_i |w_i|`.
... The `j`-th coordinate gives

`|λ| W = |∑_i w_i A_ij| ≤ ∑_i |w_i| |A_ij| ≤ W ∑_i |A_ij| ≤ W R(A)`.

Cancel the positive integer `W`."

`Foundations/WitnessAlgebra` has the integrality of `λ` in dimensions `2` and `3`. Here the
dimension `D` is a variable and the displayed chain is derived for one column `j`. Signed
quantities are pairs of natural terms, with `|P - N| = (P ∸ N) + (N ∸ P)` (`ad`):

* `ad_le_of`, `le_add_ad`, `ad_triangle`: `|x - y| ≤ z` from the two one-sided bounds, and
  `|(a + c) - (b + d)| ≤ |a - b| + |c - d|`;
* `sum_triangle`: `|∑_{i<D} p_i - ∑_{i<D} n_i| ≤ ∑_{i<D} |p_i - n_i|`, by the finite-sum bound in
  `NaturalDistance.absd_sum`;
* `sum_scale`, `major`: `∑_{i<D} ω_i α_i ≤ W ∑_{i<D} α_i` when `ω_i ≤ W` for `i < D`;
* `eigen_bound`: let `p_i`, `n_i` be the positive and negative parts of `w_i A_ij`,
  `ω_i = |w_i|`, `α_i = |A_ij|`, with `|p_i - n_i| ≤ ω_i α_i` and `ω_i ≤ W` for `i < D`, and
  `W ≥ 1`. If `L W = |∑ p_i - ∑ n_i|` (the `j`-th coordinate of `w A = λ w`, with `L = |λ|` and
  `W = |w_j|`), then `L ≤ ∑_{i<D} α_i`.

The column sum is at most `R(A)` by definition of the maximum. Not derived: the selection of
the maximizing index by a bounded scan, the integrality of `λ` for a variable dimension, and
`cor:eigenvalue-grid`.
-/

namespace LeanProofs.IPRA.Foundations.EigenvalueBound

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## Absolute differences -/

export LeanProofs.IPRA.Common (ad)

theorem ad_congr {a a' b b' : PTm k} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] ad a b ≐ ad a' b' :=
  NaturalDistance.absd_congr h₁ h₂

/-- `x ≤ y + |x - y|`. -/
theorem le_add_ad (x y : PTm k) : Γ ⊢[PRAAx] le x (y + ad x y) :=
  NaturalDistance.le_absd_l x y

/-- `|x - y| ≤ z` from `x ≤ y + z` and `y ≤ x + z`. -/
theorem ad_le_of {x y z : PTm k} (h₁ : Γ ⊢[PRAAx] le x (y + z))
    (h₂ : Γ ⊢[PRAAx] le y (x + z)) : Γ ⊢[PRAAx] le (ad x y) z :=
  NaturalDistance.absd_le h₁ h₂

/-- `|(a + c) - (b + d)| ≤ |a - b| + |c - d|`. -/
theorem ad_triangle (a b c d : PTm k) :
    Γ ⊢[PRAAx] le (ad (a + c) (b + d)) (ad a b + ad c d) :=
  NaturalDistance.absd_add a c b d

/-! ## The triangle inequality for a signed finite sum -/

variable (p n : PTm 2)

/-- The body `|p(i, x) - n(i, x)|`. -/
def adB : PTm 2 := NaturalDistance.adB p n

theorem inst2_adB (i x : PTm k) :
    inst2 (adB p n) i x = ad (inst2 p i x) (inst2 n i x) :=
  NaturalDistance.inst2_adB p n i x

theorem tri_step {D x : PTm k}
    (ih : Γ ⊢[PRAAx] le (ad (ap2 (sumF p) D x) (ap2 (sumF n) D x)) (ap2 (sumF (adB p n)) D x)) :
    Γ ⊢[PRAAx] le (ad (ap2 (sumF p) (succ D) x) (ap2 (sumF n) (succ D) x))
      (ap2 (sumF (adB p n)) (succ D) x) := by
  have t := ad_triangle (Γ := Γ) (ap2 (sumF p) D x) (ap2 (sumF n) D x) (inst2 p D x)
    (inst2 n D x)
  have u := add_le_add₂ ih (le_refl (ad (inst2 p D x) (inst2 n D x)))
  have e₂ : Γ ⊢[PRAAx] ap2 (sumF (adB p n)) D x + ad (inst2 p D x) (inst2 n D x) ≐
      ap2 (sumF (adB p n)) (succ D) x := by
    have s := sum_succ' (Γ := Γ) (adB p n) D x
    rw [inst2_adB] at s
    exact s.eqSymm
  exact le_congr (ad_congr (sum_succ' p D x).eqSymm (sum_succ' n D x).eqSymm) e₂ (le_trans t u)

/-- `|∑_{i<D} p_i - ∑_{i<D} n_i| ≤ ∑_{i<D} |p_i - n_i|`. -/
theorem sum_triangle (D x : PTm k) :
    Γ ⊢[PRAAx] le (ad (ap2 (sumF p) D x) (ap2 (sumF n) D x)) (ap2 (sumF (adB p n)) D x) :=
  NaturalDistance.absd_sum p n D x

/-! ## Majorization of a weighted sum -/

variable (ω α : PTm 2)

/-- The body `ω(i, x) α(i, x)`. -/
def wB : PTm 2 := ω * α

theorem inst2_wB (i x : PTm k) : inst2 (wB ω α) i x = inst2 ω i x * inst2 α i x := by
  simp [inst2, wB]

/-- The body `W α(i, x)`; variables `0 = i`, `1 = ⟨W, x⟩`. -/
def mB : PTm 2 := PairedSum.scaleB α

theorem mB_at (i W x : PTm k) :
    Γ ⊢[PRAAx] inst2 (mB α) i (pairT W x) ≐ W * inst2 α i x :=
  PairedSum.scale_at α i W x

/-- `∑_{i<D} W α_i = W ∑_{i<D} α_i`. -/
theorem sum_scale (D W x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (mB α)) D (pairT W x) ≐ W * ap2 (sumF α) D x :=
  PairedSum.sum_scale α D W x

theorem mul_le_right {a b c : PTm k} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (a * c) (b * c) :=
  mul_le_mul_right c h

/-- `∑_{i<D} ω_i α_i ≤ W ∑_{i<D} α_i` when `ω_i ≤ W` for `i < D`. -/
theorem major {D W x : PTm k}
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      le (inst2 ω (var 0) (Syn.shift x)) (Syn.shift W))) :
    Γ ⊢[PRAAx] le (ap2 (sumF (wB ω α)) D x) (W * ap2 (sumF α) D x) := by
  refine le_congr (.eqRefl _) (sum_scale α D W x)
    (sum_le_params (wB ω α) (mB α) x (pairT W x) D (.allI (.impI ?_)))
  rw [shift_pairT, inst2_wB]
  exact le_congr (.eqRefl _) (mB_at α _ _ _).eqSymm
    (mul_le_right (.impE hW.allOpen.wk Prf.hyp0))

/-! ## The bound -/

/-- `lem:integer-eigenvalue`, the bound, for one column and any dimension `D`: from
`L W = |∑ p_i - ∑ n_i|` with `|p_i - n_i| ≤ ω_i α_i` and `ω_i ≤ W` for `i < D`, and `W ≥ 1`,
`L ≤ ∑_{i<D} α_i`. -/
theorem eigen_bound {D W' L x : PTm k}
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      le (inst2 ω (var 0) (Syn.shift x)) (Syn.shift (succ W'))))
    (hT : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      le (inst2 (adB p n) (var 0) (Syn.shift x)) (inst2 (wB ω α) (var 0) (Syn.shift x))))
    (hE : Γ ⊢[PRAAx] L * succ W' ≐ ad (ap2 (sumF p) D x) (ap2 (sumF n) D x)) :
    Γ ⊢[PRAAx] le L (ap2 (sumF α) D x) := by
  have c₁ := sum_triangle (Γ := Γ) p n D x
  have c₂ := sum_le_params (adB p n) (wB ω α) x x D hT
  have c₃ := major ω α hW
  have c := le_trans c₁ (le_trans c₂ c₃)
  exact mul_le_cancel (le_congr (hE.eqSymm.eqTrans (mul_comm _ _)) (.eqRefl _) c)

end LeanProofs.IPRA.Foundations.EigenvalueBound
