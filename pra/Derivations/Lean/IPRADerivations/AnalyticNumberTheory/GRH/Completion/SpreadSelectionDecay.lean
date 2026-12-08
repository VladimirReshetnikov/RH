import IPRADerivations.Core.Header
import IPRADerivations.Core.Powers
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.InductionTactic

/-!
# Geometric decay of the codimension along a selected family

Let `ρ(k)` be the rank of the span of the first `k` selected translates of a source space in a
target space of dimension `dim`; `ρ` is a program `ρ : PTm 2` in the step `k` and a datum `x`, read
as `inst2 ρ k x`. This module is the greedy step of the selection as arithmetic on the sequence `ρ`,
for arbitrary terms in an arbitrary context. No linear algebra occurs.

The constants are arbitrary terms `a`, `b`, `c` with `b ≤ c + a`, and a rank fraction with numerator
`E` and denominator `E1 ≥ E + 1`. The rank fraction is *reached* at `r` when `E · dim ≤ E1 · r`,
that is, when at most the share `1 - E / E1` of the target is missing.

* `rankSequence ρ K dim x`: for every `k`, `k ≤ K → ρ(k) ≤ dim` and `k < K → ρ(k) ≤ ρ(k+1)`.
* `spreadGain ρ b c E E1 dim K x`: for every `k < K`, if the rank fraction is not reached at `ρ(k)`,
  then `b · ρ(k) + c · dim ≤ b · ρ(k+1) + c · ρ(k)`: the next translate adds at least the share
  `c / b` of the missing dimension `dim - ρ(k)`.
* `decay_step`: one step. From `b ≤ c + a`, `r ≤ dim`, `r ≤ r'` and the gain at `(r, r')`, the
  invariant "reached, or `b ^ k · dim ≤ a ^ k · dim + b ^ k · r`" passes from `(k, r)` to
  `(k + 1, r')`. The second alternative is `b ^ k · (dim - r) ≤ a ^ k · dim` without subtraction.
* `geometric_decay`: the invariant at `(K, ρ(K))`, by quantifier-free induction on `k` up to `K`
  in a context that contains the two quantified hypotheses.
* `rank_fraction_of_spread`: if moreover `1 ≤ b` and `E1 · a ^ K ≤ b ^ K`, the rank fraction is
  reached at `ρ(K)`: `E · dim ≤ E1 · ρ(K)`.
* `rank_le_of_sequence`, `one_le_rank`: `ρ(K) ≤ dim`, and `1 ≤ r` from a reached rank fraction
  with `1 ≤ E` and `1 ≤ dim`.

Not proved here: `rankSequence` and `spreadGain` are hypotheses, as is the inequality
`E1 · a ^ K ≤ b ^ K` between the number of steps and the constants. The value `ρ(0)` is not
constrained: the base case `dim ≤ dim + ρ(0)` holds for every sequence.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionDecay

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The invariant and one step -/

/-- The invariant at step `k`: the rank fraction `E / E1` is reached at `ρ(k)`, or the codimension
has decayed geometrically, `b ^ k · dim ≤ a ^ k · dim + b ^ k · ρ(k)`. -/
def invariant (ρ : PTm 2) (a b E E1 dim k x : PTm n) : Fm PTm n :=
  le (E * dim) (E1 * inst2 ρ k x) ⋎
    le (pw b k * dim) (pw a k * dim + pw b k * inst2 ρ k x)

theorem invariant_QF (ρ : PTm 2) (a b E E1 dim k x : PTm n) :
    (invariant ρ a b E E1 dim k x).QF :=
  ⟨le_QF _ _, le_QF _ _⟩

theorem subst_invariant {m : ℕ} (σ : Fin n → PTm m) (ρ : PTm 2) (a b E E1 dim k x : PTm n) :
    (invariant ρ a b E E1 dim k x).subst σ =
      invariant ρ (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ E) (Syn.subst σ E1)
        (Syn.subst σ dim) (Syn.subst σ k) (Syn.subst σ x) := by
  simp only [invariant, Fm.subst_or, subst_le, PTm.subst_mul, PTm.subst_add, subst_ap2, subst_inst2]

/-- The invariant holds at step zero for every sequence. -/
theorem invariant_zero (ρ : PTm 2) (a b E E1 dim x : PTm n) :
    Γ ⊢[PRAAx] invariant ρ a b E E1 dim zero x := by
  refine .orI₂ ?_
  refine le_congr (congrMul (pw_zero b).eqSymm (.eqRefl dim))
    (congrAdd (congrMul (pw_zero a).eqSymm (.eqRefl dim))
      (congrMul (pw_zero b).eqSymm (.eqRefl (inst2 ρ zero x)))) ?_
  exact le_add_right (one * dim) (one * inst2 ρ zero x)

/-- One greedy step. `r` and `r'` are the ranks before and after the step, `k` is the number of
steps already made. -/
theorem decay_step (a b c E E1 dim k r r' : PTm n)
    (hab : Γ ⊢[PRAAx] le b (c + a))
    (hr : Γ ⊢[PRAAx] le r dim)
    (mono : Γ ⊢[PRAAx] le r r')
    (gain : Γ ⊢[PRAAx] lt (E1 * r) (E * dim) ⟶ le (b * r + c * dim) (b * r' + c * r))
    (prev : Γ ⊢[PRAAx] le (E * dim) (E1 * r) ⋎ le (pw b k * dim) (pw a k * dim + pw b k * r)) :
    Γ ⊢[PRAAx] le (E * dim) (E1 * r') ⋎
      le (pw b (succ k) * dim) (pw a (succ k) * dim + pw b (succ k) * r') := by
  refine .orE prev ?_ ?_
  · -- The rank fraction was reached before; the rank does not decrease.
    let Δ : List (Fm PTm n) := le (E * dim) (E1 * r) :: Γ
    have was : Δ ⊢[PRAAx] le (E * dim) (E1 * r) := Prf.hyp0
    have up : Δ ⊢[PRAAx] le (E1 * r) (E1 * r') := mul_le_mul_left E1 mono.wk
    exact .orI₁ (le_trans was up)
  · refine .orE (lt_or_le (E1 * r) (E * dim)) ?_ ?_
    · -- Below the rank fraction: the gain multiplies the codimension by `a / b`.
      let Δ : List (Fm PTm n) :=
        lt (E1 * r) (E * dim) :: le (pw b k * dim) (pw a k * dim + pw b k * r) :: Γ
      have below : Δ ⊢[PRAAx] lt (E1 * r) (E * dim) := Prf.hyp0
      have dec : Δ ⊢[PRAAx] le (pw b k * dim) (pw a k * dim + pw b k * r) := Prf.hyp1
      have g : Δ ⊢[PRAAx] le (b * r + c * dim) (b * r' + c * r) := gain.wk.wk.impE below
      have hab' : Δ ⊢[PRAAx] le b (c + a) := hab.wk.wk
      have hr' : Δ ⊢[PRAAx] le r dim := hr.wk.wk
      have st : Δ ⊢[PRAAx] le (b * dim + a * r) (b * r' + a * dim) := by
        ipra_le sl g + sl hab' * sl hr'
      have next : Δ ⊢[PRAAx] le (pw b k * b * dim) (pw a k * a * dim + pw b k * b * r') := by
        ipra_le 𝔞 (pw b k) * sl st + 𝔞 a * sl dec
      exact .orI₂ (le_congr (congrMul (pw_succ b k).eqSymm (.eqRefl dim))
        (congrAdd (congrMul (pw_succ a k).eqSymm (.eqRefl dim))
          (congrMul (pw_succ b k).eqSymm (.eqRefl r'))) next)
    · -- The rank fraction is reached at `r`; the rank does not decrease.
      let Δ : List (Fm PTm n) :=
        le (E * dim) (E1 * r) :: le (pw b k * dim) (pw a k * dim + pw b k * r) :: Γ
      have was : Δ ⊢[PRAAx] le (E * dim) (E1 * r) := Prf.hyp0
      have up : Δ ⊢[PRAAx] le (E1 * r) (E1 * r') := mul_le_mul_left E1 mono.wk.wk
      exact .orI₁ (le_trans was up)

/-! ### The quantified hypotheses -/

/-- The structural properties of a rank sequence up to step `K`: for every `k`,
`k ≤ K → ρ(k) ≤ dim` and `k < K → ρ(k) ≤ ρ(k+1)`. For the rank of the span of the first `k`
selected subspaces of a space of dimension `dim` both are immediate. -/
def rankSequence (ρ : PTm 2) (K dim x : PTm n) : Fm PTm n :=
  .all ((le (var 0) (Syn.shift K) ⟶ le (inst2 ρ (var 0) (Syn.shift x)) (Syn.shift dim)) ⋏
    (lt (var 0) (Syn.shift K) ⟶
      le (inst2 ρ (var 0) (Syn.shift x)) (inst2 ρ (succ (var 0)) (Syn.shift x))))

/-- The gain of one step, for every `k < K`: if the rank fraction `E / E1` is not reached at
`ρ(k)`, that is `E1 · ρ(k) < E · dim`, then
`b · ρ(k) + c · dim ≤ b · ρ(k+1) + c · ρ(k)`,
that is `ρ(k+1) - ρ(k) ≥ (c / b) · (dim - ρ(k))`. -/
def spreadGain (ρ : PTm 2) (b c E E1 dim K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    (lt (Syn.shift E1 * inst2 ρ (var 0) (Syn.shift x)) (Syn.shift E * Syn.shift dim) ⟶
      le (Syn.shift b * inst2 ρ (var 0) (Syn.shift x) + Syn.shift c * Syn.shift dim)
        (Syn.shift b * inst2 ρ (succ (var 0)) (Syn.shift x) +
          Syn.shift c * inst2 ρ (var 0) (Syn.shift x))))

/-! ### The induction -/

/-- **Geometric decay.** After `K` steps the rank fraction is reached, or
`b ^ K · dim ≤ a ^ K · dim + b ^ K · ρ(K)`. -/
theorem geometric_decay (ρ : PTm 2) (a b c E E1 dim K x : PTm n)
    (hab : Γ ⊢[PRAAx] le b (c + a))
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadGain ρ b c E E1 dim K x) :
    Γ ⊢[PRAAx] invariant ρ a b E E1 dim K x := by
  let P : Fm PTm (n+1) :=
    invariant ρ (Syn.shift a) (Syn.shift b) (Syn.shift E) (Syn.shift E1) (Syn.shift dim) (var 0)
      (Syn.shift x)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (P := P) (invariant_QF _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [P, subst_invariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact invariant_zero ρ a b E E1 dim x
    · simp only [P, subst_invariant, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n+1)) := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have sq : Δ ⊢[PRAAx]
          (le (var 0) (Syn.shift K) ⟶ le (inst2 ρ (var 0) (Syn.shift x)) (Syn.shift dim)) ⋏
          (lt (var 0) (Syn.shift K) ⟶
            le (inst2 ρ (var 0) (Syn.shift x)) (inst2 ρ (succ (var 0)) (Syn.shift x))) :=
        seq.allOpen.wk.wk
      have hr : Δ ⊢[PRAAx] le (inst2 ρ (var 0) (Syn.shift x)) (Syn.shift dim) :=
        sq.andE₁.impE (le_of_lt hk)
      have mono : Δ ⊢[PRAAx]
          le (inst2 ρ (var 0) (Syn.shift x)) (inst2 ρ (succ (var 0)) (Syn.shift x)) :=
        sq.andE₂.impE hk
      have gain : Δ ⊢[PRAAx]
          lt (Syn.shift E1 * inst2 ρ (var 0) (Syn.shift x)) (Syn.shift E * Syn.shift dim) ⟶
            le (Syn.shift b * inst2 ρ (var 0) (Syn.shift x) + Syn.shift c * Syn.shift dim)
              (Syn.shift b * inst2 ρ (succ (var 0)) (Syn.shift x) +
                Syn.shift c * inst2 ρ (var 0) (Syn.shift x)) :=
        (show Δ ⊢[PRAAx] _ from spread.allOpen.wk.wk).impE hk
      have shifted : Δ ⊢[PRAAx] le (Syn.shift b) (Syn.shift (c + a)) :=
        (Order.shift_le hab).wk.wk
      have hab' : Δ ⊢[PRAAx] le (Syn.shift b) (Syn.shift c + Syn.shift a) := by
        simpa only [Syn.shift, PTm.subst_add] using shifted
      exact decay_step (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift E) (Syn.shift E1)
        (Syn.shift dim) (var 0) (inst2 ρ (var 0) (Syn.shift x))
        (inst2 ρ (succ (var 0)) (Syn.shift x)) hab' hr mono gain ih
  simpa only [P, subst_invariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-! ### The rank fraction after enough steps -/

/-- If `E1 · a ^ K ≤ b ^ K`, the geometric alternative of the invariant gives the rank
fraction. -/
theorem reached_of_invariant (ρ : PTm 2) (a b E E1 dim K x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le (E + one) E1)
    (enough : Γ ⊢[PRAAx] le (E1 * pw a K) (pw b K))
    (inv : Γ ⊢[PRAAx] invariant ρ a b E E1 dim K x) :
    Γ ⊢[PRAAx] le (E * dim) (E1 * inst2 ρ K x) := by
  refine .orE inv Prf.hyp0 ?_
  let Δ : List (Fm PTm n) := le (pw b K * dim) (pw a K * dim + pw b K * inst2 ρ K x) :: Γ
  have dec : Δ ⊢[PRAAx] le (pw b K * dim) (pw a K * dim + pw b K * inst2 ρ K x) := Prf.hyp0
  have hE' : Δ ⊢[PRAAx] le (E + one) E1 := hE.wk
  have en : Δ ⊢[PRAAx] le (E1 * pw a K) (pw b K) := enough.wk
  have hb' : Δ ⊢[PRAAx] le one b := hb.wk
  have scaled : Δ ⊢[PRAAx] le (pw b K * (E * dim)) (pw b K * (E1 * inst2 ρ K x)) := by
    ipra_le 𝔞 E1 * sl dec + 𝔞 dim * sl en + 𝔞 (pw b K) * 𝔞 dim * sl hE'
  exact Common.mul_cancel_le (pw_one_le hb' K) scaled

/-- **The rank fraction of the selected family.** If `b ≤ c + a`, the rank sequence is bounded
and nondecreasing, every step below the rank fraction gains the share `c / b` of the missing
dimension, and `E1 · a ^ K ≤ b ^ K`, then `E · dim ≤ E1 · ρ(K)`. -/
theorem rank_fraction_of_spread (ρ : PTm 2) (a b c E E1 dim K x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (c + a))
    (hE : Γ ⊢[PRAAx] le (E + one) E1)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x)
    (spread : Γ ⊢[PRAAx] spreadGain ρ b c E E1 dim K x)
    (enough : Γ ⊢[PRAAx] le (E1 * pw a K) (pw b K)) :
    Γ ⊢[PRAAx] le (E * dim) (E1 * inst2 ρ K x) :=
  reached_of_invariant ρ a b E E1 dim K x hb hE enough
    (geometric_decay ρ a b c E E1 dim K x hab seq spread)

/-- The rank after `K` steps is at most the target dimension. -/
theorem rank_le_of_sequence (ρ : PTm 2) (K dim x : PTm n)
    (seq : Γ ⊢[PRAAx] rankSequence ρ K dim x) :
    Γ ⊢[PRAAx] le (inst2 ρ K x) dim := by
  have at_K : Γ ⊢[PRAAx] (le K K ⟶ le (inst2 ρ K x) dim) ⋏
      (lt K K ⟶ le (inst2 ρ K x) (inst2 ρ (succ K) x)) := by
    simpa only [Fm.subst_and, Fm.subst_imp, subst_le, subst_lt, subst_inst2, PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.allE K seq
  exact at_K.andE₁.impE (le_refl K)

/-- A positive product has a positive right factor. -/
theorem one_le_right_factor {a r : PTm n} (h : Γ ⊢[PRAAx] le one (a * r)) :
    Γ ⊢[PRAAx] le one r := by
  refine .orE (zero_or_succ r) ?_ ?_
  · have vanishes : ((r ≐ zero) :: Γ) ⊢[PRAAx] a * r ≐ zero :=
      (congrMul (.eqRefl a) Prf.hyp0).eqTrans (mul_zero a)
    exact lt_zero_absurd _ (le_congr (.eqRefl one) vanishes h.wk)
  · exact Common.one_le_of_pos Prf.hyp0

/-- A reached rank fraction with `1 ≤ E` in a nonzero target has positive rank. -/
theorem one_le_rank (E E1 dim r : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hdim : Γ ⊢[PRAAx] le one dim)
    (reached : Γ ⊢[PRAAx] le (E * dim) (E1 * r)) :
    Γ ⊢[PRAAx] le one r :=
  one_le_right_factor (le_trans (Common.one_le_mul E dim hE hdim) reached)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSelectionDecay
