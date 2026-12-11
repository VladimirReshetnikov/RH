import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SumSplit

/-!
# Dyadic averaging of finite character intervals

A rectangle sums a window of fixed length over consecutive shifts. Doubling
the number of shifts changes the average by the difference of two square
rectangles at the endpoints. This identity holds for arbitrary finite rows,
and hence for the positive and negative parts of a character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterIntervals

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff
  (absd absd_congr absd_le absd_scale_eq le_absd_l le_absd_r)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sum of `f(s+i,x)` for `i<L`. -/
abbrev window (f : PTm 2) (s L x : PTm n) : PTm n :=
  ap2 (sumF (offB f)) L (pairT s x)

ipra_subst window [subst_ap2, subst_pairT]

/-- A row of shifted windows, with packed parameter `⟨L,⟨s,x⟩⟩`. -/
def shiftedWindow (f : PTm 2) : PTm 2 :=
  window f (fstT (sndT (var 1))+var 0) (fstT (var 1)) (sndT (sndT (var 1)))

/-- The sum of the length-`L` windows at the first `h` shifts of `s`. -/
def rectangle (f : PTm 2) (s h L x : PTm n) : PTm n :=
  ap2 (sumF (shiftedWindow f)) h (pairT L (pairT s x))

ipra_subst rectangle [subst_ap2, subst_pairT]

theorem shifted_window_at (f : PTm 2) (i s L x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedWindow f) i (pairT L (pairT s x)) ≐ window f (s+i) L x := by
  simp only [shiftedWindow, window, inst2, subst_ap2, subst_pairT, subst_fstT, subst_sndT,
    PTm.subst_add, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) L (pairT s x)
  exact congrAp2 (sumF (offB f)) (fst_pair L _) (Common.congrPairT
    (congrAdd ((congrFst tail).eqTrans (fst_pair s x)) (.eqRefl i))
    ((congrSnd tail).eqTrans (snd_pair s x)))

private theorem window_start (f : PTm 2) (L x : PTm n) {s t : PTm n}
    (h : Γ ⊢[PRAAx] s ≐ t) : Γ ⊢[PRAAx] window f s L x ≐ window f t L x :=
  congrAp2 (sumF (offB f)) (.eqRefl L) (Common.congrPairT h (.eqRefl x))

/-- Split the window at a given length. -/
theorem window_split (f : PTm 2) (s L h x : PTm n) :
    Γ ⊢[PRAAx] window f s (L+h) x ≐ window f s L x + window f (s+L) h x := by
  refine (sum_split (offB f) L h (pairT s x)).eqTrans (congrAdd (.eqRefl _) ?_)
  refine sum_congr_bounded (offB (offB f)) (offB f) (pairT L (pairT s x)) (pairT (s+L) x) h ?_
  ipra_enter [_hi] using [subst_pairT]
  exact (inst2_offB_pair (offB f) _ _ _).eqTrans
    ((inst2_offB_pair f _ _ _).eqTrans
      ((congrInst2 f (by ipra_ring) (.eqRefl _)).eqTrans (inst2_offB_pair f _ _ _).eqSymm))

private theorem rectangle_split (f : PTm 2) (s h L x : PTm n) :
    Γ ⊢[PRAAx] rectangle f s (two*h) L x ≐ rectangle f s h L x + rectangle f (s+h) h L x := by
  have split := sum_split (Γ := Γ) (shiftedWindow f) h h (pairT L (pairT s x))
  refine (congrAp2 (sumF (shiftedWindow f)) (by ipra_ring) (.eqRefl _)).eqTrans
    (split.eqTrans (congrAdd (.eqRefl _) ?_))
  refine sum_congr_bounded (offB (shiftedWindow f)) (shiftedWindow f)
    (pairT h (pairT L (pairT s x))) (pairT L (pairT (s+h) x)) h ?_
  ipra_enter [_hi] using [subst_pairT]
  exact (inst2_offB_pair (shiftedWindow f) _ _ _).eqTrans
    ((shifted_window_at f _ _ _ _).eqTrans ((window_start f _ _ (by ipra_ring)).eqTrans
      (shifted_window_at f _ _ _ _).eqSymm))

private theorem paired_windows_at (f : PTm 2) (i s t L K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (PairedSum.mixB (shiftedWindow f) (shiftedWindow f)) i
        (pairT (pairT L (pairT s x)) (pairT K (pairT t x))) ≐
      window f (s+i) L x + window f (t+i) K x :=
  (PairedSum.mix_at (shiftedWindow f) (shiftedWindow f) i _ _).eqTrans
    (congrAdd (shifted_window_at f i s L x) (shifted_window_at f i t K x))

private theorem endpoint_balance (f : PTm 2) (s h L x : PTm n) :
    Γ ⊢[PRAAx] rectangle f s h L x + rectangle f (s+L) h h x ≐
      rectangle f (s+h) h L x + rectangle f s h h x := by
  let start := pairT (pairT L (pairT s x)) (pairT h (pairT (s+L) x))
  let finish := pairT (pairT L (pairT (s+h) x)) (pairT h (pairT s x))
  let body := shiftedWindow f
  let paired := PairedSum.mixB body body
  refine (PairedSum.sum_mix body body h (pairT L (pairT s x)) (pairT h (pairT (s+L) x))).eqSymm.eqTrans
    ((sum_congr_bounded paired paired start finish h ?_).eqTrans
      (PairedSum.sum_mix body body h (pairT L (pairT (s+h) x)) (pairT h (pairT s x))))
  ipra_enter [_hi]
  simp only [start, finish, subst_pairT, PTm.subst_add]
  let s' := Syn.shift s
  let L' := Syn.shift L
  let h' := Syn.shift h
  let x' := Syn.shift x
  let i := (var 0 : PTm (n+1))
  let Δ := lt i (Syn.shift h) :: Γ.map Fm.shift
  have lengthOrder : Δ ⊢[PRAAx] window f (s'+i) (L'+h') x' ≐ window f (s'+i) (h'+L') x' :=
    congrAp2 (sumF (offB f)) (add_comm _ _) (.eqRefl _)
  have balance := (window_split f (s'+i) L' h' x').eqSymm.eqTrans
    (lengthOrder.eqTrans ((window_split f (s'+i) h' L' x').eqTrans (add_comm _ _)))
  exact (paired_windows_at f i s' (s'+L') L' h' x').eqTrans
    ((congrAdd (.eqRefl _) (window_start f h' x' (by ipra_ring))).eqTrans
      (balance.eqTrans ((congrAdd (window_start f L' x' (by ipra_ring)) (.eqRefl _)).eqTrans
        (paired_windows_at f i (s'+h') s' L' h' x').eqSymm)))

/-- The exact difference of two consecutive dyadic averages after clearing the denominators. -/
theorem dyadic_balance (f : PTm 2) (s h L x : PTm n) :
    Γ ⊢[PRAAx] two*rectangle f s h L x + rectangle f (s+L) h h x ≐
      rectangle f s (two*h) L x + rectangle f s h h x := by
  ipra_lc natEq (endpoint_balance f s h L x) - natEq (rectangle_split f s h L x)

/-- The first average has exactly one shift. -/
theorem rectangle_one (f : PTm 2) (s L x : PTm n) :
    Γ ⊢[PRAAx] rectangle f s one L x ≐ window f s L x :=
  (sum_singleton (shiftedWindow f) (pairT L (pairT s x))).eqTrans
    ((shifted_window_at f zero s L x).eqTrans (window_start f L x (add_zero s)))

/-- Absolute value of a rectangle for a signed row given in two natural parts. -/
def rectangleAbs (f g : PTm 2) (s h L x : PTm n) : PTm n :=
  absd (rectangle f s h L x) (rectangle g s h L x)

ipra_subst rectangleAbs [AbsDiff.absd, subst_rectangle]

/-- Absolute value of a signed window. -/
def windowAbs (f g : PTm 2) (s L x : PTm n) : PTm n :=
  absd (window f s L x) (window g s L x)

ipra_subst windowAbs [AbsDiff.absd, subst_window]

/-- Doubling the number of shifts costs only the two signed endpoint rectangles. -/
theorem dyadic_abs_bound (f g : PTm 2) (s h L x : PTm n) :
    Γ ⊢[PRAAx] le (two*rectangleAbs f g s h L x)
      (rectangleAbs f g s (two*h) L x + rectangleAbs f g s h h x +
        rectangleAbs f g (s+L) h h x) := by
  let f2 := rectangle f s (two*h) L x
  let g2 := rectangle g s (two*h) L x
  let fs := rectangle f s h h x
  let gs := rectangle g s h h x
  let fe := rectangle f (s+L) h h x
  let ge := rectangle g (s+L) h h x
  let F := rectangle f s h L x
  let G := rectangle g s h L x
  let bound := absd f2 g2+absd fs gs+absd fe ge
  have fp : Γ ⊢[PRAAx] two*F+fe ≐ f2+fs := dyadic_balance f s h L x
  have gp : Γ ⊢[PRAAx] two*G+ge ≐ g2+gs := dyadic_balance g s h L x
  have forward : Γ ⊢[PRAAx] le (two*F) (two*G+bound) := by
    dsimp only [bound]
    ipra_le sl (le_absd_l f2 g2) + sl (le_absd_l fs gs) + sl (le_absd_r fe ge)
      with -natEq fp + natEq gp
  have backward : Γ ⊢[PRAAx] le (two*G) (two*F+bound) := by
    dsimp only [bound]
    ipra_le sl (le_absd_r f2 g2) + sl (le_absd_r fs gs) + sl (le_absd_l fe ge)
      with natEq fp - natEq gp
  exact le_congr (absd_scale_eq two F G) (.eqRefl _) (absd_le forward backward)

/-- The two endpoint charges for each dyadic step before level `j`. -/
def endpointBudget (f g : PTm 2) (s L x B j : PTm n) : Fm PTm n :=
  let s' := Syn.shift s
  let L' := Syn.shift L
  let x' := Syn.shift x
  let B' := Syn.shift B
  let h : PTm (n+1) := pw two (var 0)
  .all (lt (var 0) (Syn.shift j) ⟶
    (le (rectangleAbs f g s' h h x') (B'*h) ⋏
      le (rectangleAbs f g (s'+L') h h x') (B'*h)))

ipra_subst endpointBudget [Syn.shift_subst, Syn.subst_shift, subst_rectangleAbs]

private theorem budget_at (f g : PTm 2) (s L x B j i : PTm n)
    (budget : Γ ⊢[PRAAx] endpointBudget f g s L x B j) (hi : Γ ⊢[PRAAx] lt i j) :
    let h := pw two i
    Γ ⊢[PRAAx] le (rectangleAbs f g s h h x) (B*h) ⋏
      le (rectangleAbs f g (s+L) h h x) (B*h) := by
  ipra_elim budget at i with [hi] using [endpointBudget, subst_rectangleAbs]

/-- The original interval is at most the terminal dyadic average plus `j·B`,
with the common denominator `2^j` kept explicit. -/
theorem dyadic_telescope (f g : PTm 2) (s L x B j : PTm n)
    (budget : Γ ⊢[PRAAx] endpointBudget f g s L x B j) :
    Γ ⊢[PRAAx] le (pw two j*windowAbs f g s L x)
      (rectangleAbs f g s (pw two j) L x + j*B*pw two j) := by
  let S := Syn.shift s
  let N := Syn.shift L
  let X := Syn.shift x
  let K := Syn.shift B
  let i : PTm (n+1) := var 0
  let I : Fm PTm (n+1) :=
    le (pw two i*windowAbs f g S N X)
      (rectangleAbs f g S (pw two i) N X + i*K*pw two i)
  ipra_qfind_upto j with I (le_QF _ _) [I, i, S, N, X, K, subst_rectangleAbs, subst_windowAbs]
  · have base : Γ ⊢[PRAAx] rectangleAbs f g s one L x ≐ windowAbs f g s L x :=
      absd_congr (rectangle_one f s L x) (rectangle_one g s L x)
    ipra_rw [pw_zero two]
    ipra_le 0 with natEq base
  · ipra_step [old, hi] with [budget] using [I, i, S, N, X, K, subst_rectangleAbs, subst_windowAbs]
    have charges := budget_at f g S N X K (Syn.shift j) i budget hi
    ipra_rw [(pw_succ two i).eqTrans (mul_comm _ _), succ_eq_add_one i]
    let h := pw two i
    change _ ⊢[PRAAx] le ((two*h)*windowAbs f g S N X)
      (rectangleAbs f g S (two*h) N X + (i+one)*K*(two*h))
    change _ ⊢[PRAAx] le (h*windowAbs f g S N X) (rectangleAbs f g S h N X + i*K*h) at old
    ipra_le 2 * sl old + sl (dyadic_abs_bound f g S h N X) + sl charges.andE₁ + sl charges.andE₂

/-- Combining the terminal and endpoint budgets bounds the initial signed interval. -/
theorem interval_bound (f g : PTm 2) (s L x B j : PTm n)
    (budget : Γ ⊢[PRAAx] endpointBudget f g s L x B j)
    (terminal : Γ ⊢[PRAAx] le (rectangleAbs f g s (pw two j) L x) (two*pw two j*B)) :
    Γ ⊢[PRAAx] le (windowAbs f g s L x) ((j+two)*B) := by
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two j)
  have telescope := dyadic_telescope f g s L x B j budget
  ipra_le! with [telescope, terminal]

#print axioms window_split
#print axioms dyadic_balance
#print axioms dyadic_abs_bound
#print axioms dyadic_telescope
#print axioms interval_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DyadicCharacterIntervals
