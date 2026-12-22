import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows
import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEval
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticOrthogonality

/-!
# Weighted truncations of the quartic character

For a prime `p = 4m + 1`, the four coefficient bodies are `quartC0`, …, `quartC3`.
The real and imaginary parts are the differences of classes `0, 2` and `1, 3`, respectively.
Each class has exactly `m` elements. Abel's bound gives a Gaussian L1 bound
`2m · G(s)` on any weighted window starting at `s`. The same factor controls
the difference between two truncations of the evaluator.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Each component contributes one class count to the L1 bound. -/
theorem quartic_window_count {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] ap2 (sumF quartC2) p m + ap2 (sumF quartC3) p m ≐ two * m := by
  have h := (quart_orth hp hpm).andE₂.andE₂
  exact (congrAdd h.andE₁ h.andE₂).eqTrans (by ipra_ring)

/-- Compare the count with the factor used in the original precision budgets. -/
theorem quartic_count_le_budget {p m : PTm k} (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] le (two * m) (num 4 * p) := by
  refine le_congr (.eqRefl _) (congrMul (.eqRefl _) hpm.eqSymm) ?_
  unfold qchP
  ipra_le 14 * 𝔞 m + 4

/-- The weighted sum of one class over `s ≤ x < s + R`. -/
abbrev quarticWindowSum (C G : PTm 2) (p m z s R : PTm k) : PTm k :=
  ap2 (sumF (tailB C G)) R (pairT (pairT s (pairT p m)) (pairT s z))

/-- Each component costs at most `m` times the initial weight, at any length. -/
theorem quartic_weighted_window_count (G : PTm 2) {p m z : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm k) :
    Γ ⊢[PRAAx] le (gnorm (quarticWindowSum quartC0 G p m z s R) (quarticWindowSum quartC1 G p m z s R)
      (quarticWindowSum quartC2 G p m z s R) (quarticWindowSum quartC3 G p m z s R))
      (two * m * inst2 G s z) := by
  have pos := prime_eq_succ_pred hp
  have re := window_tail_count quartC0 quartC2 G pos (quart_mean_re hp hpm) hG s R
  have im := window_tail_count quartC1 quartC3 G pos (quart_mean_im hp hpm) hG s R
  exact le_congr (.eqRefl _) ((add_mul _ _ _).eqSymm.eqTrans
    (congrMul (quartic_window_count hp hpm) (.eqRefl _))) (Common.add_le_add re im)

/-- The coarser factor used by the existing truncation estimates. -/
theorem quartic_weighted_window (G : PTm 2) {p m z : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm k) :
    Γ ⊢[PRAAx] le (gnorm (quarticWindowSum quartC0 G p m z s R) (quarticWindowSum quartC1 G p m z s R)
      (quarticWindowSum quartC2 G p m z s R) (quarticWindowSum quartC3 G p m z s R))
      (num 4 * p * inst2 G s z) := by
  exact le_trans (quartic_weighted_window_count G hp hpm hG s R)
    (mul_le_mul_right _ (quartic_count_le_budget hpm))

/-! ## The actual evaluator table -/

/-- The four class bodies in the order of the coefficients of powers of `i`. -/
abbrev quarticClass (j : Fin 4) : PTm 2 := ![quartC0, quartC1, quartC2, quartC3] j

private abbrev quarticClassValue (j : Fin 4) (m : PTm k) : PTm k :=
  ![succ zero, qchJ m, qchW2 m, qchW3 m] j

private theorem inst2_quarticClass (j : Fin 4) (c m : PTm k) :
    inst2 (quarticClass j) c m = qchU m c * eqb (qchR m c) (quarticClassValue j m) := by
  fin_cases j
  · exact inst2_quartC0 c m
  · exact inst2_quartC1 c m
  · exact inst2_quartC2 c m
  · exact inst2_quartC3 c m

/-- Each class absorbs the unit bit at any index, before or after reduction modulo p. -/
theorem quartic_unit_at (j : Fin 4) (c : PTm k) {p m : PTm k} (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (quarticClass j) c m ≐
      eqb (gcd c p) (succ zero) * inst2 (quarticClass j) c m := by
  rw [inst2_quarticClass]
  exact et_absorb_bit (.eqRefl _) (Common.congrEqb
    (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl c) hpm) (.eqRefl _))

/-- Every class already carries the unit bit used in the evaluator table. -/
theorem quartic_unit (j : Fin 4) (x : PTm k) {p m : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (quarticClass j) (rem x p) m ≐
      eqb (gcd x p) (succ zero) * inst2 (quarticClass j) (rem x p) m :=
  (quartic_unit_at j (rem x p) hpm).eqTrans
    (congrMul (Common.congrEqb (Multiplicative.gcd_rem hp x) (.eqRefl _)) (.eqRefl _))

/-- The series in the evaluator table and the weighted window use the same terms. -/
private theorem quartic_suffix_at (G : PTm 2) (j : Fin 4) (i N z : PTm k) {p m : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB G (quarticClass j))) i (pairT N (pairT p (pairT z m))) ≐
      inst2 (tailB (quarticClass j) G) i (pairT (pairT (succ N) (pairT p m)) (pairT (succ N) z)) := by
  let C := quarticClass j
  exact (offB_at (tabSerB G C) i N (pairT p (pairT z m))).eqTrans
    ((et_ser_at G C (N + i) p z m).eqTrans ((etl_ring_uwx _ _ _).eqTrans
      ((congrMul (.eqRefl _) (quartic_unit j _ hp hpm).eqSymm).eqTrans (tailB_at_succ C G i N p m z).eqSymm)))

/-- The prefix series for a quartic class in the evaluator's weighted table. -/
abbrev quarticSeriesSum (G : PTm 2) (p m z N : PTm k) (j : Fin 4) : PTm k :=
  ap2 (sumF (tabSerB G (quarticClass j))) N (pairT p (pairT z m))

private theorem quartic_series_split (G : PTm 2) (j : Fin 4) {p m z N M : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] quarticSeriesSum G p m z M j ≐ quarticSeriesSum G p m z N j +
      quarticWindowSum (quarticClass j) G p m z (succ N) (monus M N) := by
  let body := tabSerB G (quarticClass j)
  let R := monus M N
  let param := pairT p (pairT z m)
  refine ((congrAp2 (sumF body) (eq_add_of_le hNM) (.eqRefl _)).eqTrans (sum_split body N R param)).eqTrans ?_
  refine congrAdd (.eqRefl _) (sum_congr_bounded (offB body) (tailB (quarticClass j) G)
    (pairT N param) (pairT (pairT (succ N) (pairT p m)) (pairT (succ N) z)) R ?_)
  ipra_enter [_hi] with [hp] using [body, param, subst_pairT]
  exact quartic_suffix_at G j (var 0) (Syn.shift N) (Syn.shift z) hp (qch_shift_pm hpm).wk

/-- The Gaussian L1 distance of two values stored as four nonnegative coefficients. -/
abbrev quarticDist (a b : Fin 4 → PTm k) : PTm k :=
  gnorm (a 0 + b 2) (a 1 + b 3) (a 2 + b 0) (a 3 + b 1)

/-- The L1 difference of the two truncations costs at most `2m · G(N+1)`. -/
theorem quartic_series_cauchy_count (G : PTm 2) {p m z N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticSeriesSum G p m z M) (quarticSeriesSum G p m z N)) (two * m * inst2 G (succ N) z) := by
  have split (j : Fin 4) := quartic_series_split G j (z := z) (prime_eq_succ_pred hp) hpm hNM
  have e := congrAdd (cps_absd_cut (split 0) (split 2)) (cps_absd_cut (split 1) (split 3))
  exact le_congr e.eqSymm (.eqRefl _) (quartic_weighted_window_count G hp hpm hG (succ N) (monus M N))

/-- The original bound used in the evaluator precision estimates. -/
theorem quartic_series_cauchy (G : PTm 2) {p m z N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticSeriesSum G p m z M) (quarticSeriesSum G p m z N)) (num 4 * p * inst2 G (succ N) z) :=
  le_trans (quartic_series_cauchy_count G hp hpm hG hNM) (mul_le_mul_right _ (quartic_count_le_budget hpm))

/-- The four natural coefficients of the Gaussian evaluation of the actual weighted table. -/
abbrev quarticTableValues (G : PTm 2) (p m z N : PTm k) (j : Fin 4) : PTm k :=
  evP (tabB G) (zero : PTm 2) (quarticClass j) (quarticClass (j + 2)) p (tabPar N p z) m

/-- The evaluated tables with certified root weights satisfy the count bound. -/
theorem quartic_eval_cauchy_count {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K a b : PTm k) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticTableValues rwG p m (pairT K (pairT a b)) M)
        (quarticTableValues rwG p m (pairT K (pairT a b)) N))
        (two * m * rootWeight K a b (succ N)) := by
  let z := pairT K (pairT a b)
  have read (n : PTm k) (j : Fin 4) :
      Γ ⊢[PRAAx] quarticTableValues rwG p m z n j ≐ quarticSeriesSum rwG p m z n j :=
    tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) (Common.one_le_of_pos (prime_eq_succ_pred hp))
  have re := AbsDiff.absd_congr (congrAdd (read M 0) (read N 2)) (congrAdd (read M 2) (read N 0))
  have im := AbsDiff.absd_congr (congrAdd (read M 1) (read N 3)) (congrAdd (read M 3) (read N 1))
  exact le_congr (congrAdd re im).eqSymm (congrMul (.eqRefl _) (rwG_at K a b (succ N)))
    (quartic_series_cauchy_count rwG hp hpm (rwG_anti z) hNM)

/-- The original bound used in the evaluator precision estimates. -/
theorem quartic_eval_cauchy {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K a b : PTm k) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticTableValues rwG p m (pairT K (pairT a b)) M)
        (quarticTableValues rwG p m (pairT K (pairT a b)) N))
        (num 4 * p * rootWeight K a b (succ N)) :=
  le_trans (quartic_eval_cauchy_count hp hpm hNM K a b) (mul_le_mul_right _ (quartic_count_le_budget hpm))

#print axioms quartic_window_count
#print axioms quartic_weighted_window_count
#print axioms quartic_series_cauchy_count
#print axioms quartic_eval_cauchy_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
