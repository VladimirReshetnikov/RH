import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.CharacterTableWindows
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.MeanZeroBridge

/-!
# Truncation errors for the quadratic evaluator

For `N ≤ M`, cancel the common prefix and remove the redundant unit
factor from each summand. The remaining `M − N` terms form a window
starting at `N + 1`. Thus the series and the evaluated tables have
the same error bound `⌊p/2⌋ · w(N+1)` for the dyadic root weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open AbsDiff (absd absd_congr)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-- `quadP` carries its unit factor: `χp(n mod p) = [gcd(n, p) = 1] · χp(n mod p)` (`p ≥ 1`). -/
theorem etl_quadP_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadP (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadP (rem n p) p :=
  evaluator_support_at quadP (Common.one_le_of_pos hp1) (quad_unit_factorP p) n

/-- `quadM` carries its unit factor: `χm(n mod p) = [gcd(n, p) = 1] · χm(n mod p)` (`p ≥ 1`). -/
theorem etl_quadM_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadM (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadM (rem n p) p :=
  evaluator_support_at quadM (Common.one_le_of_pos hp1) (quad_unit_factorM p) n

/-- One term of the series tail is one term of the window at `s = N + 1`: for a character carrying its unit
factor at `(N + i) + 1`, `tabSerB W χ (N + i) = χ(((N + 1) + i) mod p, p) · W((N + 1) + i, y)`. -/
theorem etl_ser_tail_pt (χ W : PTm 2) (i N p y : PTm d)
    (hu : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) p) p ≐
      eqb (gcd (succ (N + i)) p) (succ zero) * inst2 χ (rem (succ (N + i)) p) p) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB W χ)) i (pairT N (pairT p (pairT y p))) ≐
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) :=
  table_suffix_at χ W i N p y p hu

/-- The series tail `Σ_{i<R} tabSerB W χ (N + i)` is the window sum at `s = N + 1`. -/
theorem etl_ser_tail_sum (χ W : PTm 2) {p : PTm d} (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hu : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (n' p' : PTm m), (Δ ⊢[PRAAx] p' ≐ succ (pred p')) →
      (Δ ⊢[PRAAx] inst2 χ (rem n' p') p' ≐ eqb (gcd n' p') (succ zero) * inst2 χ (rem n' p') p'))
    (R N y : PTm d) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (tabSerB W χ))) R (pairT N (pairT p (pairT y p))) ≐
      ap2 (sumF (tailB χ W)) R (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) := by
  refine sum_congr_bounded _ _ _ _ R ?_
  ipra_enter [_hi] with [hp1] using [subst_pairT]
  exact etl_ser_tail_pt χ W (var 0) (Syn.shift N) (Syn.shift p) (Syn.shift y)
    (hu (succ (Syn.shift N + var 0)) (Syn.shift p) hp1)

/-- The original estimate for the tail of the two series. -/
theorem etl_quad_tail_le {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b N R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))))
        (ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p)))))
      (two * p * rootWeight K a b (succ N)) := by
  let y := pairT K (pairT a b)
  have hp1 := prime_eq_succ_pred hp
  have cP := etl_ser_tail_sum quadP rwG hp1 (fun n' p' h => etl_quadP_unit n' p' h) R N y
  have cM := etl_ser_tail_sum quadM rwG hp1 (fun n' p' h => etl_quadM_unit n' p' h) R N y
  exact le_trans (le_congr (absd_congr cP cM).eqSymm (.eqRefl _) (quad_tail_count hp hodd K a b (succ N) R))
    (mul_le_mul_right _ (quad_count_le_budget p))

/-- The absolute difference of the two signed truncations, using crossed sums. -/
theorem quad_series_cauchy_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)))
        (ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p))))
      (half p * rootWeight K a b (succ N)) := by
  let y := pairT K (pairT a b)
  have hq := Common.one_le_of_pos (prime_eq_succ_pred hp)
  have split := cps_absd_cut (real_table_split quadP rwG y hq (quad_unit_factorP p) hNM)
    (real_table_split quadM rwG y hq (quad_unit_factorM p) hNM)
  exact le_congr split.eqSymm (.eqRefl _) (quad_tail_count hp hodd K a b (succ N) (monus M N))

/-- The original estimate for the signed truncations. -/
theorem quad_series_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)))
        (ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p))))
      (two * p * rootWeight K a b (succ N)) :=
  le_trans (quad_series_cauchy_count hp hodd K a b hNM) (mul_le_mul_right _ (quad_count_le_budget p))

/-- Evaluating the table preserves the period-count estimate. -/
theorem quad_eval_cauchy_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p))
      (half p * rootWeight K a b (succ N)) := by
  let z := pairT K (pairT a b)
  exact le_congr (.eqRefl _) (congrMul (quad_orth_neg hp hodd) (rwG_at K a b (succ N)))
    (real_table_cauchy_count quadP quadM rwG z (Common.one_le_of_pos (prime_eq_succ_pred hp))
      (quad_unit_factorP p) (quad_unit_factorM p) (quad_orth hp hodd) (rwG_anti z) hNM)

/-- The original estimate for the table evaluations. -/
theorem quad_eval_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p))
      (two * p * rootWeight K a b (succ N)) :=
  le_trans (quad_eval_cauchy_count hp hodd K a b hNM) (mul_le_mul_right _ (quad_count_le_budget p))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
