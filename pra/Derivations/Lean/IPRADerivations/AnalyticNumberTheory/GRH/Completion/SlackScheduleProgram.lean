import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringGuard

/-!
# A slack program that gives the continuation schedule enough Taylor degree

Notation as in `ActualScheduleClock`, `ActualScheduleWindow` and `ChartRecentringGuard`. At the stage
`t` with the demand `k` of the stage `t+1` and the datum `x`: `τ = stepTail (cap(t,x)) (k+2)`
(`tail`), `m = 4τ + k + extra(t,k,x)` (`halfDegree`), `d+1 = 2m` the number of coefficients of the
germ of the stage `t`, `d' = ⌊k/5⌋ ∸ 1` the degree of the stage `t+1`, and the window of the stage
`t+1` has the argument floor `A = 32τ + k` (`ActualScheduleWindow.floor_next`). The per-node
statement `KernelNodesReduction.nodeKernelRecentring` compares, for `j ≤ d'`, a weight with the
truncated exponential `E_(K_j)(a_i/2)` of order `K_j = (d+1) ∸ j ≥ d - d' + 1`, at the precision
`s = (k+3) + (d'+1) + L` (`nodePrecision`, the precision used by `KernelNodesPole`).

On the schedule without slack the order `d - d' + 1 ≈ 8τ` is far below the size `≈ 22τ` of the
largest half argument `a_i/2` on the window, so the truncated exponential cannot match the kernel
and the node statement is false for large demands. Here the slack is chosen so that the order pays
for the Taylor tail. With the grid `g`, its shift `u₀/v₀` at the datum `(0,x)` and
`c = ⌈u₀/v₀⌉ = ⌊(u₀ + v₀ - 1)/v₀⌋` (`shiftCeil`, divisor written `succ (pred v₀)`), and a program
`ℓ(x)` (the moment-cap exponent `L`):

  `taylorSlack(t,k,x) = 252 τ + 8 k + 16 c + ℓ(x) + 3`,

so that `m = 256 τ + 9 k + 16 c + ℓ(x) + 3`. Put `R = A + 2c = 32τ + k + 2c` (`taylorRadius`,
`radius_floor`), the natural-number bound intended for `|a_i/2|` on the window of the stage `t+1`
(the window has `2 + ⌊2Av₀/u₀⌋` doublings, so `(u₀/v₀) · log(n_i/b) / 2 ≤ ln 2 · (A + 1.5 u₀/v₀)`
up to the offset and the log clock). Proved here, as object derivations for free terms:

* `taylor_slack_at`: the slack program read at `(t,k,x)`;
* `half_degree_closed`: `m = 131081 k + 130816 b₃ + 256 b₄ + 785411 + (16 c + ℓ(x))` with
  `b₃ = binaryLength (3(B+1))`, `b₄ = binaryLength (4(B+1))`, `B = cap(t,x)`;
* `degree_gap`: `16 R + s + 1 + d' ≤ d + 1`, i.e. `d - d' + 1 ≥ 16 (A + 2c) + s + 1`;
* `order_gap`: `16 R + s + 1 ≤ (d+1) ∸ j` for every `j ≤ d'`, the order of every truncated
  exponential of the node rows.

The constant `16` (instead of the `6` of `e/6 < 1/2`) is the one for which the tail estimate of
`SlackScheduleTail` has an elementary proof (`m^m ≤ 8^m m!`, `SlackScheduleFactorial`).

Not proved here: nothing is assumed; the module has no hypotheses. That `|a_i/2| ≤ R` on the
window is not proved here (it is a statement about the harmonic logarithm `logPoint` of the nodes).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open ActualScheduleClock (tail subst_tail halfDegree demand degreeProgram degree_at degree_succ)
open ActualScheduleWindow (floorAt floor_next)
open ChartRecentringGuard (capAt subst_capAt tail_closed)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The programs -/

/-- `⌈u₀/v₀⌉` for the shift `u₀/v₀` of the grid at the datum `(0,x)`: `⌊(u₀ + v₀ - 1)/v₀⌋`, with
the divisor written `succ (pred v₀)`. -/
def shiftCeil (g : Grid) (x : PTm n) : PTm n :=
  quo (scalarAt g.shiftNumerator (pairT zero x)+pred (scalarAt g.shiftDenominator (pairT zero x)))
    (succ (pred (scalarAt g.shiftDenominator (pairT zero x))))
ipra_subst shiftCeil [subst_scalarAt]

/-- The part of the slack that does not grow with the demand: `16 c + ℓ(x)`. -/
def slackOffset (g : Grid) (ℓ : PTm 1) (x : PTm n) : PTm n := num 16*shiftCeil g x+capAt ℓ x
ipra_subst slackOffset [subst_shiftCeil,subst_capAt]

/-- The slack program `252 τ + 8 k + 16 c + ℓ(x) + 3` in the variables `(t, k, x)`. -/
def taylorSlack (cap : PTm 2) (g : Grid) (ℓ : PTm 1) : PTm 3 :=
  num 252*tail cap (var 0) (var 1) (var 2)+num 8*var 1+slackOffset g ℓ (var 2)+num 3

theorem taylor_slack_at (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x : PTm n) :
    inst3 (taylorSlack cap g ℓ) t k x = num 252*tail cap t k x+num 8*k+slackOffset g ℓ x+num 3 := by
  show Syn.subst ![t,k,x] (taylorSlack cap g ℓ) = _
  simp [taylorSlack,subst_tail,subst_slackOffset]

/-- The radius `R = A + 2c`, `A = 32 τ + k` the argument floor of the window of the stage `t+1`. -/
def taylorRadius (cap : PTm 2) (g : Grid) (t k x : PTm n) : PTm n :=
  num 32*tail cap t k x+k+two*shiftCeil g x
ipra_subst taylorRadius [subst_tail,subst_shiftCeil]

theorem radius_floor (cap : PTm 2) (g : Grid) (t k x : PTm n) :
    Γ ⊢[PRAAx] taylorRadius cap g t k x ≐ floorAt cap (succ t) k x+two*shiftCeil g x :=
  congrAdd (floor_next cap t k x).eqSymm (.eqRefl _)

/-- The precision of the node rows at the stage `t`: `s = (k+3) + (d'+1) + ℓ(x)`. -/
def nodePrecision (ℓ : PTm 1) (k d' x : PTm n) : PTm n := succ (k+two)+succ d'+capAt ℓ x
ipra_subst nodePrecision [subst_capAt]

/-! ### The half degree in closed form -/

/-- `m = 256 τ + 9 k + 16 c + ℓ(x) + 3 = 131081 k + 130816 b₃ + 256 b₄ + 785411 + (16 c + ℓ(x))`. -/
theorem half_degree_closed (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] halfDegree cap (taylorSlack cap g ℓ) t k x ≐
      num 131081*k+num 130816*binaryLength (num 3*(inst2 cap t x+one))+
        num 256*binaryLength (two*(two*(inst2 cap t x+one)))+num 785411+slackOffset g ℓ x := by
  have c := tail_closed (Γ := Γ) (inst2 cap t x) k
  unfold halfDegree
  rw [taylor_slack_at]
  unfold tail
  ipra_lc 256*natEq c

/-! ### The degree gap -/

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

private theorem succ_pred_le (q : PTm n) : Γ ⊢[PRAAx] le (succ (pred q)) (succ q) := by
  refine .orE (zero_or_succ q) ?_ ?_
  · have h : ((q ≐ zero) :: Γ) ⊢[PRAAx] q ≐ zero := Prf.hyp0
    exact le_congr (congrSucc ((congrPred h).eqTrans pred_zero)).eqSymm (congrSucc h).eqSymm (le_refl (succ zero))
  · exact le_congr Prf.hyp0 (.eqRefl _) (le_succ_self q)

/-- `d - d' + 1 ≥ 16 R + s + 1`, written without subtraction: `16 R + s + 1 + d' ≤ d + 1`. -/
theorem degree_gap (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x : PTm n) :
    Γ ⊢[PRAAx] le (num 16*taylorRadius cap g t k x+nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x+one+
        inst3 degreeProgram (succ t) k x)
      (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)) := by
  have hd := degree_succ (Γ := Γ) cap (taylorSlack cap g ℓ) t k x
  unfold halfDegree at hd
  rw [taylor_slack_at] at hd
  have ha := succ_pred_le (Γ := Γ) (quo k (num 5))
  have hb := Division.mul_quo_le (Γ := Γ) (x := k) five_succ
  rw [degree_at (succ t) k x]
  unfold taylorRadius nodePrecision
  unfold slackOffset at hd
  ipra_le 2*sl ha+sl hb+3*𝔞 (quo k (num 5))+𝔞 (capAt ℓ x)+1 with natEq hd

/-- `X + j ≤ a` gives `X ≤ a ∸ j`. -/
theorem le_monus_of_add_le {X j a : PTm n} (h : Γ ⊢[PRAAx] le (X+j) a) : Γ ⊢[PRAAx] le X (monus a j) := by
  have e : Γ ⊢[PRAAx] a ≐ (X+monus a (X+j))+j := (eq_add_of_le h).eqTrans (by ipra_ring)
  have m : Γ ⊢[PRAAx] monus a j ≐ X+monus a (X+j) := (congrMonus e (.eqRefl j)).eqTrans (add_monus _ _)
  exact le_congr (.eqRefl _) m.eqSymm (le_add_right X _)

/-- For every `j ≤ d'`, the truncation order `K_j = (d+1) ∸ j` of the node rows is at least
`16 R + s + 1`. -/
theorem order_gap (cap : PTm 2) (g : Grid) (ℓ : PTm 1) (t k x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ (inst3 degreeProgram (succ t) k x))) :
    Γ ⊢[PRAAx] le (num 16*taylorRadius cap g t k x+nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x+one)
      (monus (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap g ℓ)) t k x) x)) j) :=
  le_monus_of_add_le (le_trans (add_le_add_left _ (Common.le_of_lt_succ hj)) (degree_gap cap g ℓ t k x))

#print axioms half_degree_closed
#print axioms degree_gap
#print axioms order_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SlackScheduleProgram
