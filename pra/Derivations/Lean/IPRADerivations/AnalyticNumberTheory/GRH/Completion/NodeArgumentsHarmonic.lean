import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesTerm
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The half Taylor arguments of the window nodes are at most the Taylor radius

Notation as in `PrimeRemainderDyadicLaplaceQuadrature` and `ActualScheduleWindow`: at the datum `y`
the grid `g` has the shift `u/v`, the dyadic denominator `b`, the offset `o`, the mesh factor `m`
and the harmonic horizon `H`, `F = H!`; the node `i` is `n_i = b + o + i` and its Taylor argument is

  `a_i = (u/v) · G_i/F`,   `G_i = S(n_i m, F) ∸ S(b m, F)`   (`logPoint`, `fractionalLog`),

with `S(N, F) = ∑_{j<N} ⌊F/(j+1)⌋`. Write `a/2` for `KernelNodesTerm.halfPoint a`.

The argument is bounded from above directly by the harmonic sum, so no log-clock or horizon condition
is needed: one doubling of the cutoff adds at most `F` to `S` (each of the `A` quotients
`⌊F/(j+1)⌋`, `A ≤ j < 2A`, is at most `F/(A+1)`), hence `G_i ≤ k F` when `n_i ≤ 2^k b`, and
`|a_i/2| ≤ u k / (2v)`. Proved here, as object derivations for free terms:

* `harmonic_doubling_upper`: `S(2A, F) ∸ S(A, F) ≤ F` for `A ≥ 1`
  (from `PrimeRemainderFractionalHarmonicLog.harmonic_suffix_bound`);
* `harmonic_doublings_upper`: `S(2^k A, F) ∸ S(A, F) ≤ k F` for `A ≥ 1`, by quantifier-free
  induction on `k`;
* `log_upper`: `fractionalLog a b m F ≤ k F` for `a ≤ 2^k b`, `b, m ≥ 1`;
* `half_argument_bound`: `|a_i/2| ≤ R` under `sourceReady g y`, `n_i ≤ 2^k b` and `u k ≤ 2 R v`;
* `half_bounded_of_window`: `halfBounded (argumentBody g) M y R`, i.e. `|a_i/2| ≤ R` for
  every node `i < M`, under `sourceReady g y` and `windowRoom g y M D b R`: `M = 2^D b`, the denominator at
  `y` is `b`, `o ≤ b`, `2 ≤ 2^D`, and `u (D+1) ≤ 2 R v` (then `n_i ≤ 2b + 2^D b ≤ 2^(D+1) b`);
* `stage_half_bounded`: for the stage family `ActualScheduleFamily.stageGrid g₀` at the stage
  datum `(t,x)`, every node `i` of the window `M` of the stage `t+1` at the demand `k`
  (`inst3 (windowProgram (stageGrid g₀) cap) (t+1) k x`) satisfies `|a_i/2| ≤ R`,
  `R = 32τ + k + 2⌈u₀/v₀⌉` (`SlackScheduleProgram.taylorRadius`), under `sourceReady` at `(t,x)`,
  `1 ≤ u` at `(t,x)` and the guard `offsetRoom g₀ x`: `o₀ ≤ b₀` at the base datum. The window has
  `D = 2 + ⌊2Av₀/u₀⌋` doublings with `A = 32τ + k`, so `u₀ (D+1) ≤ 3u₀ + 2Av₀ ≤ 2(A + 2c)v₀`
  with `c v₀ ≥ u₀` for `c = ⌈u₀/v₀⌉`.

Not proved here: the displayed hypotheses. On the stage family the only one that is not already a
hypothesis of `SlackScheduleStage.taylor_stage_node_pole_contradiction` (where `sourceReady` comes
from `density` and `1 ≤ u` from `guards`) is the offset guard `offsetRoom g₀ x`: `o₀ ≤ b₀`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsHarmonic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid meshScale nodeDen nodeNum sourceReady subst_sourceReady
  argumentBody argument_body_at)
open PrimeRemainderDyadicLaplaceLogNode (logPoint)
open PrimeRemainderFractionalHarmonicLog (fractionalLog harmonic_suffix_bound)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open KernelNodesTerm (halfPoint)
open ActualScheduleWindow (doublings windowProgram window_at floorAt succ_pred)
open ActualScheduleFamily (stageGrid at_stage doublings_stage)
open SlackScheduleProgram (shiftCeil taylorRadius radius_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### Upper bounds for the harmonic sums -/

/-- One doubling of the cutoff adds at most `F` to the harmonic sum. -/
theorem harmonic_doubling_upper (A F : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (monus (S (A+A) F) (S A F)) F :=
  Common.mul_cancel_le hA (harmonic_suffix_bound A F A)

private def upperLaw (A F k : PTm n) : Fm PTm n :=
  le (monus (S (pw two k*A) F) (S A F)) (k*F)
ipra_subst upperLaw [S]

/-- `k` doublings of the cutoff add at most `k F` to the harmonic sum. -/
theorem harmonic_doublings_upper (A F k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (monus (S (pw two k*A) F) (S A F)) (k*F) := by
  have all : Γ ⊢[PRAAx] .all (upperLaw (Syn.shift A) (Syn.shift F) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_upperLaw]
    · unfold upperLaw S
      ipra_rw [pw_zero two, one_mul A, monus_self _, zero_mul F]
      exact le_refl zero
    · let a := Syn.shift A
      let f := Syn.shift F
      let i : PTm (n+1) := var 0
      let Δ := upperLaw a f i :: Γ.map Fm.shift
      let P := pw two i*a
      let δ := monus (S (P+P) f) (S P f)
      have ha : Δ ⊢[PRAAx] le one a := by simpa [Δ,a,Fm.shift,Syn.shift,one] using hA.shift.wk
      have hP : Δ ⊢[PRAAx] le one P := by ipra_metric_pos
      have start := eq_add_of_le (S_mono f (le_congr (one_mul a) (.eqRefl P)
        (mul_le_mul_right a (unit_positive (Γ := Δ) i))))
      have read : Δ ⊢[PRAAx] S (P+P) f ≐ S P f+δ := eq_add_of_le (S_mono f (le_add_right P P))
      have double : Δ ⊢[PRAAx] pw two (succ i)*a ≐ P+P := by
        dsimp only [P]
        ipra_rw [pw_succ two i]
        ipra_ring
      unfold upperLaw
      ipra_rw [double]
      have target : Δ ⊢[PRAAx] monus (S (P+P) f) (S a f) ≐ monus (S P f) (S a f)+δ :=
        Common.monus_of_eq (read.eqTrans ((congrAdd start (.eqRefl δ)).eqTrans (add_assoc _ _ _)))
      ipra_rw [target]
      exact le_congr (.eqRefl _) (succ_mul i f).eqSymm (add_le_add₂ Prf.hyp0 (harmonic_doubling_upper P f hP))
  change Γ ⊢[PRAAx] upperLaw A F k
  ipra_simpa_inst [subst_upperLaw] using all.allE k

/-- The harmonic log of a node at most `k` doublings to the right of the base point is at most
`k F`. -/
theorem log_upper (a b m F k : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (reach : Γ ⊢[PRAAx] le a (pw two k*b)) :
    Γ ⊢[PRAAx] le (fractionalLog a b m F) (k*F) := by
  have inside : Γ ⊢[PRAAx] le (a*m) (pw two k*(b*m)) := by ipra_le! with [mul_le_mul_right m reach]
  have mono : Γ ⊢[PRAAx] le (fractionalLog a b m F) (monus (S (pw two k*(b*m)) F) (S (b*m) F)) :=
    Order.monus_le_of_le_add (le_trans (S_mono F inside) (Common.le_add_monus _ _))
  exact le_trans mono (harmonic_doublings_upper (b*m) F k (by ipra_metric_pos))

/-! ### One node -/

/-- `|a_i/2| ≤ R` when `n_i ≤ 2^k b` and `u k ≤ 2 R v`. -/
theorem half_argument_bound (g : Grid) (i y k R : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g y)
    (reach : Γ ⊢[PRAAx] le (nodeNum g i y) (pw two k*nodeDen g y))
    (pay : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator y*k) (two*R*scalarAt g.shiftDenominator y)) :
    Γ ⊢[PRAAx] bounded (halfPoint (inst2 (argumentBody g) i y)) R one := by
  rw [argument_body_at]
  let u := scalarAt g.shiftNumerator y
  let v := scalarAt g.shiftDenominator y
  let F := fact (scalarAt g.source.horizon y)
  let G := fractionalLog (nodeNum g i y) (nodeDen g y) (meshScale g y) F
  have hv : Γ ⊢[PRAAx] le one v := hs.andE₂.andE₂.andE₁
  have hm : Γ ⊢[PRAAx] le one (meshScale g y) :=
    (dyadic_mesh_factor (scalarAt g.logClock y) (scalarAt g.gridClock y) hs.andE₁).andE₁
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hG : Γ ⊢[PRAAx] le G (k*F) := log_upper _ _ _ F k (unit_positive _) hm reach
  unfold halfPoint PrimeRemainderDyadicLaplaceQuadrature.argument logPoint
  ipra_bound_arith with [radius_bounded u v hv, radius_bounded G F hF, radius_bounded one two Common.one_le_two]

/-! ### The window -/

/-- `|a_i/2| ≤ R` at every node `i < M` at the datum `y`. -/
def halfBounded (argument : PTm 2) (M y R : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ bounded (halfPoint (inst2 argument (var 0) (Syn.shift y))) (Syn.shift R) one)
ipra_subst halfBounded [Syn.shift_subst,Syn.subst_shift]

/-- The room of the window `M = 2^D b` at the datum `y` for the radius `R`: the dyadic denominator
is `b`, the offset is at most `b`, `2 ≤ 2^D`, and `u (D+1) ≤ 2 R v`. -/
def windowRoom (g : Grid) (y M D b R : PTm n) : Fm PTm n :=
  (M ≐ pw two D*b) ⋏ (nodeDen g y ≐ b) ⋏ le (scalarAt g.offset y) b ⋏ le two (pw two D) ⋏
    le (scalarAt g.shiftNumerator y*succ D) (two*R*scalarAt g.shiftDenominator y)
ipra_subst windowRoom [nodeDen,subst_scalarAt]

theorem half_bounded_point (g : Grid) (i y M D b R : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g y)
    (room : Γ ⊢[PRAAx] windowRoom g y M D b R) (hi' : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] bounded (halfPoint (inst2 (argumentBody g) i y)) R one := by
  unfold windowRoom at room
  ipra_rcases room as ⟨hM, hden, hoff, hD, pay⟩
  ipra_rw [hM] at hi'
  have reach : Γ ⊢[PRAAx] le (nodeNum g i y) (pw two (succ D)*nodeDen g y) := by
    unfold nodeNum
    ipra_rw [hden, pw_succ two D]
    ipra_le sl hi'+sl hoff+sl (mul_le_mul_right b hD)+1
  exact half_argument_bound g i y (succ D) R hs reach pay

/-- `|a_i/2| ≤ R` at every node of the window `M = 2^D b`. -/
theorem half_bounded_of_window (g : Grid) (y M D b R : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g y)
    (room : Γ ⊢[PRAAx] windowRoom g y M D b R) :
    Γ ⊢[PRAAx] halfBounded (argumentBody g) M y R := by
  unfold halfBounded
  ipra_enter [hi] with [hs, room] using [subst_sourceReady, subst_windowRoom]
  exact half_bounded_point g (var 0) _ _ _ _ _ hs room hi

/-! ### The stage family -/

/-- The offset guard at the base datum: `o₀ ≤ b₀`. -/
def offsetRoom (g₀ : Grid) (x : PTm n) : Fm PTm n := le (scalarAt g₀.offset x) (nodeDen g₀ x)
ipra_subst offsetRoom [nodeDen,subst_scalarAt]

/-- On the stage family, `|a_i/2| ≤ R` at every node `i` of the window of the stage `t+1`, at the
stage datum `(t,x)`, for the Taylor radius `R = 32τ + k + 2⌈u₀/v₀⌉`. -/
theorem stage_half_bounded (g₀ : Grid) (cap : PTm 2) (t k x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT t x))
    (pos : Γ ⊢[PRAAx] le one (scalarAt (stageGrid g₀).shiftNumerator (pairT t x)))
    (offset : Γ ⊢[PRAAx] offsetRoom g₀ x) :
    Γ ⊢[PRAAx] halfBounded (argumentBody (stageGrid g₀)) (inst3 (windowProgram (stageGrid g₀) cap) (succ t) k x)
      (pairT t x) (taylorRadius cap (stageGrid g₀) t k x) := by
  let g := stageGrid g₀
  let y := pairT t x
  let A := floorAt cap (succ t) k x
  let u := scalarAt g₀.shiftNumerator x
  let v := scalarAt g₀.shiftDenominator x
  let q := quo (two*A*v) (succ (pred u))
  let c := shiftCeil g x
  rw [window_at]
  have hden : Γ ⊢[PRAAx] nodeDen g y ≐ nodeDen g (pairT zero x) := by
    unfold nodeDen
    ipra_rw [at_stage g₀.gridClock t x, at_stage g₀.gridClock zero x]
  have hoff : Γ ⊢[PRAAx] le (scalarAt g.offset y) (nodeDen g (pairT zero x)) := by
    unfold nodeDen
    ipra_rw [at_stage g₀.offset t x, at_stage g₀.gridClock zero x]
    exact offset
  have hD : Γ ⊢[PRAAx] le two (pw two (doublings g A x)) := by
    unfold doublings
    ipra_pow_le
  have hu : Γ ⊢[PRAAx] scalarAt g.shiftNumerator y ≐ u := at_stage _ t x
  have hv : Γ ⊢[PRAAx] scalarAt g.shiftDenominator y ≐ v := at_stage _ t x
  have pos' : Γ ⊢[PRAAx] le one u := le_congr (.eqRefl _) hu pos
  have hv1 : Γ ⊢[PRAAx] le one v := le_congr (.eqRefl _) hv hs.andE₂.andE₂.andE₁
  have hq' : Γ ⊢[PRAAx] le (u*q) (two*A*v) := by
    have hq : Γ ⊢[PRAAx] le (succ (pred u)*q) (two*A*v) := Division.mul_quo_le (.eqRefl _)
    ipra_rw [succ_pred pos'] at hq
    exact hq
  have hcv : Γ ⊢[PRAAx] le u (v*c) := by
    have hc : Γ ⊢[PRAAx] c ≐ quo (u+pred v) (succ (pred v)) := by
      unfold c shiftCeil
      ipra_rw [at_stage g₀.shiftNumerator zero x, at_stage g₀.shiftDenominator zero x]
    have hlt : Γ ⊢[PRAAx] lt (u+pred v) (succ (pred v)*succ (quo (u+pred v) (succ (pred v)))) :=
      Division.lt_mul_succ_quo (.eqRefl _)
    have hcv0 : Γ ⊢[PRAAx] le u (succ (pred v)*quo (u+pred v) (succ (pred v))) := by ipra_le sl hlt
    ipra_rw [← hc] at hcv0
    ipra_rw [succ_pred hv1] at hcv0
    exact hcv0
  have pay : Γ ⊢[PRAAx] le (scalarAt g.shiftNumerator y*succ (doublings g A x))
      (two*taylorRadius cap g t k x*scalarAt g.shiftDenominator y) := by
    ipra_rw [hu, hv, doublings_stage g₀ A x, radius_floor cap g t k x]
    change Γ ⊢[PRAAx] le (u*succ (two+q)) (two*(A+two*c)*v)
    ipra_le sl hq'+3*sl hcv+𝔞 v*𝔞 c
  exact half_bounded_of_window g y _ (doublings g A x) (nodeDen g (pairT zero x)) _ hs
    (.andI (.eqRefl _) (.andI hden (.andI hoff (.andI hD pay))))

#print axioms harmonic_doublings_upper
#print axioms half_bounded_of_window
#print axioms stage_half_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsHarmonic
