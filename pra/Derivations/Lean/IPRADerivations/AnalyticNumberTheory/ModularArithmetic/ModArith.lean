import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-!
# GRH in iPRA, step 21: arithmetic modulo a positive divisor

Coefficients of polynomials modulo `p` are compared after reduction, so the convolution algebra
needs remainders to respect sums, products and finite sums. For a divisor `M = c + 1`:

* `rem_add_rems`: `(x + y) rem M = ((x rem M) + (y rem M)) rem M`;
* `rem_mul_rems`: `(x · y) rem M = ((x rem M) · (y rem M)) rem M`;
* `rem_add_congr`, `rem_mul_congr`: equal remainders of the summands (factors) give equal
  remainders of the sum (product);
* `rem_sum_congr`: library sums `Σ_{i<N} f(i, x)` and `Σ_{i<N} g(i, y)` have equal remainders when
  their terms do, below `N`.

These are the positive-modulus laws from `Division` and `ModularCertificate`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Adding a multiple of the divisor does not change the remainder. -/
theorem rem_add_mul' {x M c q : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + M * q) M ≐ rem x M :=
  Prf.andE₂ (Division.div_mod_add_mul hM)

theorem rem_add_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (x' + y') M :=
  DiophantineNumberTheory.ModularCertificate.rem_add_congr (Common.pos_of_succ hM) hx hy

theorem rem_mul_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (x' * y') M :=
  DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 (Common.pos_of_succ hM) hx hy

/-- A remainder of a remainder. -/
theorem rem_rem' (x : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (rem x M) M ≐ rem x M :=
  Division.rem_idempotent hM

/-- An exact readback as a remainder also gives equality after reduction. -/
theorem rem_eq_of_eq_rem {x y M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (h : Γ ⊢[PRAAx] x ≐ rem y M) : Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  (congrAp2 remF h (.eqRefl _)).eqTrans (rem_rem' y hM)

theorem rem_add_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (rem x M + rem y M) M :=
  rem_add_congr hM (rem_rem' x hM).eqSymm (rem_rem' y hM).eqSymm

theorem rem_mul_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (rem x M * rem y M) M :=
  rem_mul_congr hM (rem_rem' x hM).eqSymm (rem_rem' y hM).eqSymm

/-- Library sums with termwise equal remainders have equal remainders. -/
theorem rem_sum_congr (f g : PTm 2) (x y N : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M :=
  DiophantineNumberTheory.ModularCertificate.sum_congr_mod f g (Common.pos_of_succ hM) h

/-- A finite sum of pointwise sums modulo a positive modulus is the
sum of the two finite sums modulo that same modulus. -/
theorem rem_sum_add (f g h : PTm 2) (q N x y z : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (inst2 g (var 0) (Syn.shift y) + inst2 h (var 0) (Syn.shift z)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) q ≐ rem (ap2 (sumF g) N y + ap2 (sumF h) N z) q := by
  let i : PTm (k+1) := var 0
  ipra_qfind_upto N with
    (rem (ap2 (sumF f) i (Syn.shift x)) (Syn.shift q) ≐
      rem (ap2 (sumF g) i (Syn.shift y) + ap2 (sumF h) i (Syn.shift z)) (Syn.shift q))
    only [i, Fm.subst_eq, rem, subst_ap2, PTm.subst_add]
  · exact (congrAp2 remF (sum_zero f x) (.eqRefl q)).eqTrans
      (congrAp2 remF ((add_zero zero).eqSymm.eqTrans
        (congrAdd (sum_zero g y).eqSymm (sum_zero h z).eqSymm)) (.eqRefl q))
  · refine (congrAp2 remF (sum_succ' f i (Syn.shift x)) (.eqRefl _)).eqTrans ?_
    refine (rem_add_congr (Common.pos_shift (Common.pos_of_one_le hq)).wk.wk
      Prf.hyp1 pointwise.atBoundedStep).eqTrans ?_
    refine congrAp2 remF ?_ (.eqRefl _)
    refine .eqTrans ?_ (congrAdd (sum_succ' g i (Syn.shift y)).eqSymm (sum_succ' h i (Syn.shift z)).eqSymm)
    ipra_ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
