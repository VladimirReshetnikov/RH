import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticOrthogonality
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTable

/-!
# Tails of the quadratic character evaluator

The general estimate `window_tail_count` uses the common period count.
Here `quad_orth` supplies equality of the two counts modulo an odd prime
`p`, and `quad_bound` bounds their sum. The evaluator uses the coarser
estimate `2p · w(s)` for the weight `w(n) = ⌊2^k n^(−a/b)⌋` of `RootWeight`.

For truncations at `N ≤ M`, the common prefix cancels. Removing the
redundant unit factor from the remaining terms gives a weighted window
of length `M − N` starting at `N + 1` (`etl_ser_tail_sum`). The resulting
estimate is `quad_series_cauchy` for the sums and `quad_eval_cauchy` for
the two evaluated tables.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_congr)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-! ## Quadratic character prefixes -/

/-- The periodic reading of the quadratic character: `perB quadP (n, ⟨p, p⟩) = quadP(n mod p, p)`. -/
theorem quad_per_at (n p : PTm d) : Γ ⊢[PRAAx] inst2 (perB quadP) n (pairT p p) ≐ inst2 quadP (rem n p) p :=
  perB_at quadP n p p

/-- **Corollary**: for an odd prime `p`, the partial sums of the quadratic character modulo `p` satisfy
`|Σ_{n<x} χp(n mod p) − Σ_{n<x} χm(n mod p)| ≤ p`. -/
theorem quad_partial_le {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (x : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB quadP)) x (pairT p p)) (ap2 (sumF (perB quadM)) x (pairT p p))) p :=
  char_partial_le quadP quadM (prime_eq_succ_pred hp) (quad_bound p) (quad_orth hp hodd) x

/-! ## The quadratic character with the evaluator weights -/

/-- The summand of the quadratic window: `χp((s + i) mod p, p) · ⌊2^k (s + i)^(−a/b)⌋`. -/
theorem quad_tail_at (χ : PTm 2) (i s p K a b : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ rwG) i (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))) ≐
      inst2 χ (rem (s + i) p) p * rootWeight K a b (s + i) :=
  (tailB_at χ rwG i s p p (pairT K (pairT a b))).eqTrans (congrMul (.eqRefl _) (rwG_at K a b (s + i)))

/-- For the quadratic character modulo an odd prime `p` and the weights `w_n = ⌊2^k n^(−a/b)⌋`,
`|Σ_{i≤L} χ(s + i) w_{s+i}| ≤ 2p · w_s`, as the distance of the two parts. -/
theorem quad_tail {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b s L : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadP rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadM rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b))))))
      (two * p * rootWeight K a b s) := by
  have h := window_tail quadP quadM rwG (prime_eq_succ_pred hp) (quad_bound p) (quad_orth hp hodd)
    (rwG_anti (pairT K (pairT a b))) s L
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K a b s)) h

/-! ## The evaluator form -/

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
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) := by
  exact (offB_at (tabSerB W χ) i N (pairT p (pairT y p))).eqTrans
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

/-- The tail bound of the series: `|Σ_{N≤n<N+R} χp-terms − Σ_{N≤n<N+R} χm-terms| ≤ 2p · w_{N+1}`. -/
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
  exact le_congr (absd_congr cP cM).eqSymm (congrMul (.eqRefl _) (rwG_at K a b (succ N)))
    (window_tail_length quadP quadM rwG hp1 (quad_bound p) (quad_orth hp hodd) (rwG_anti y) (succ N) R)

/-- The truncations of the weighted quadratic series of the evaluator table at `N ≤ M` differ by at
most `2p · w_{N+1}`: with `S±(N) = Σ_{n<N} [gcd(n+1, p) = 1] w_{n+1} χ±((n+1) mod p)` (`tabSerB rwG quadP/quadM`)
and `w_n = ⌊2^k n^(−a/b)⌋`, `|(S⁺(M) − S⁻(M)) − (S⁺(N) − S⁻(N))| ≤ 2p · w_{N+1}`, in natural numbers
`|(S⁺(M) + S⁻(N)) − (S⁻(M) + S⁺(N))| ≤ 2p · w_{N+1}`. -/
theorem quad_series_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)))
        (ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p))))
      (two * p * rootWeight K a b (succ N)) := by
  let R := monus M N
  let z := pairT p (pairT (pairT K (pairT a b)) p)
  have split (χ : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG χ)) M z ≐
      ap2 (sumF (tabSerB rwG χ)) N z + ap2 (sumF (offB (tabSerB rwG χ))) R (pairT N z) :=
    (congrAp2 (sumF (tabSerB rwG χ)) (eq_add_of_le hNM) (.eqRefl _)).eqTrans (sum_split (tabSerB rwG χ) N R z)
  exact le_congr (cps_absd_cut (split quadP) (split quadM)).eqSymm (.eqRefl _)
    (etl_quad_tail_le hp hodd K a b N R)

/-- The signed values
`evP − evM` of the table `A_N` at the quadratic character, for `N ≤ M`, differ by at most `2p · w_{N+1}`. -/
theorem quad_eval_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p))
      (two * p * rootWeight K a b (succ N)) := by
  have hq1 := Common.one_le_of_pos (prime_eq_succ_pred hp)
  let y := pairT K (pairT a b)
  have eM := tab_eval rwG quadP quadM (N := M) (y := y) (t := p) hq1
  have eN := tab_eval rwG quadP quadM (N := N) (y := y) (t := p) hq1
  exact le_congr (abel_absd_congr (congrAdd eM.andE₁ eN.andE₂) (congrAdd eM.andE₂ eN.andE₁)).eqSymm (.eqRefl _)
    (quad_series_cauchy hp hodd K a b hNM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
