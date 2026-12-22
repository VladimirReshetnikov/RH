import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.QuadraticCharacterWindows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTable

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
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-- A coefficient with a residue unit factor is unchanged by that factor at its original index. -/
private theorem etl_unit_factor (n p U : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) {c : PTm d}
    (hc : Γ ⊢[PRAAx] c ≐ eqb (gcd (rem n p) p) (succ zero) * U) :
    Γ ⊢[PRAAx] c ≐ eqb (gcd n p) (succ zero) * c :=
  et_absorb_bit hc (Common.congrEqb (Multiplicative.gcd_rem hp1 n).eqSymm (.eqRefl _))

/-- `quadP` carries its unit factor: `χp(n mod p) = [gcd(n, p) = 1] · χp(n mod p)` (`p ≥ 1`). -/
theorem etl_quadP_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadP (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadP (rem n p) p := by
  apply etl_unit_factor n p (rb p (rem n p)) hp1
  rw [inst2_quadP]
  exact .eqRefl _

/-- `quadM` carries its unit factor: `χm(n mod p) = [gcd(n, p) = 1] · χm(n mod p)` (`p ≥ 1`). -/
theorem etl_quadM_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadM (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadM (rem n p) p := by
  apply etl_unit_factor n p (monus (succ zero) (rb p (rem n p))) hp1
  rw [inst2_quadM]
  exact .eqRefl _

/-- One term of the series tail is one term of the window at `s = N + 1`: for a character carrying its unit
factor at `(N + i) + 1`, `tabSerB W χ (N + i) = χ(((N + 1) + i) mod p, p) · W((N + 1) + i, y)`. -/
theorem etl_ser_tail_pt (χ W : PTm 2) (i N p y : PTm d)
    (hu : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) p) p ≐
      eqb (gcd (succ (N + i)) p) (succ zero) * inst2 χ (rem (succ (N + i)) p) p) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB W χ)) i (pairT N (pairT p (pairT y p))) ≐
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) :=
  (offB_at (tabSerB W χ) i N (pairT p (pairT y p))).eqTrans
    ((et_ser_at W χ (N + i) p y p).eqTrans ((etl_ring_uwx _ _ _).eqTrans
      ((congrMul (.eqRefl _) hu.eqSymm).eqTrans (tailB_at_succ χ W i N p p y).eqSymm)))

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

private theorem etl_quad_tail_le_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b N R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))))
        (ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p)))))
      (half p * rootWeight K a b (succ N)) := by
  let y := pairT K (pairT a b)
  have hp1 := prime_eq_succ_pred hp
  have cP := etl_ser_tail_sum quadP rwG hp1 (fun n' p' h => etl_quadP_unit n' p' h) R N y
  have cM := etl_ser_tail_sum quadM rwG hp1 (fun n' p' h => etl_quadM_unit n' p' h) R N y
  exact le_congr (absd_congr cP cM).eqSymm (.eqRefl _) (quad_tail_count hp hodd K a b (succ N) R)

/-- The original estimate for the tail of the two series. -/
theorem etl_quad_tail_le {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b N R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))))
        (ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p)))))
      (two * p * rootWeight K a b (succ N)) :=
  le_trans (etl_quad_tail_le_count hp hodd K a b N R) (mul_le_mul_right _ (quad_count_le_budget p))

/-- The absolute difference of the two signed truncations, using crossed sums. -/
theorem quad_series_cauchy_count {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)))
        (ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p))))
      (half p * rootWeight K a b (succ N)) := by
  let R := monus M N
  let z := pairT p (pairT (pairT K (pairT a b)) p)
  have split (χ : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG χ)) M z ≐
      ap2 (sumF (tabSerB rwG χ)) N z + ap2 (sumF (offB (tabSerB rwG χ))) R (pairT N z) :=
    (congrAp2 (sumF (tabSerB rwG χ)) (eq_add_of_le hNM) (.eqRefl _)).eqTrans (sum_split (tabSerB rwG χ) N R z)
  exact le_congr (cps_absd_cut (split quadP) (split quadM)).eqSymm (.eqRefl _)
    (etl_quad_tail_le_count hp hodd K a b N R)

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
  have hq1 := Common.one_le_of_pos (prime_eq_succ_pred hp)
  let y := pairT K (pairT a b)
  have eM := tab_eval rwG quadP quadM (N := M) (y := y) (t := p) hq1
  have eN := tab_eval rwG quadP quadM (N := N) (y := y) (t := p) hq1
  exact le_congr (abel_absd_congr (congrAdd eM.andE₁ eN.andE₂) (congrAdd eM.andE₂ eN.andE₁)).eqSymm (.eqRefl _)
    (quad_series_cauchy_count hp hodd K a b hNM)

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
