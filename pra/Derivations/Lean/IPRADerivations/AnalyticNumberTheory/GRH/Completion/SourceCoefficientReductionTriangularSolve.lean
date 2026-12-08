import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.SumSplit

/-!
# Forward substitution for a unitriangular table of signed pairs

A signed table `T` stores in the cell `(i, s)` a pair of natural numbers, read as the integer
`fstT - sndT`. For such a table with `N` rows and a column index `j`, this module computes by
primitive recursion a sequence `solutionColumn T N j` of `N` signed pairs and proves that it solves
the lower triangular system with unit diagonal and right-hand side the `j`-th unit vector:

    V[i] = [i = j] - Σ_{s < i} T[i][s] · V[s]            (i < N).

Only the cells of `T` strictly below the diagonal are read. The computation repeats `N` times the
sweep that recomputes every entry from the entries above it; after `k` sweeps the first `k` entries
have their final values (`stable`), which is proved by induction on a bounded formula.

Statements, for arbitrary terms in an arbitrary context:

* `solution_recurrence`: the entry `i < N` of the solution is the normalized signed pair
  `solved T V i j` computed from the entries above it;
* `solution_balance`: the same equation written in natural numbers,
  `fstT V[i] + P = [i = j] + Q + sndT V[i]`, where `P` and `Q` are the positive and the negative
  part of `Σ_{s < i} T[i][s] · V[s]`;
* `solution_magnitude_le`: if `fstT T[i][s] + sndT T[i][s] ≤ M` for all `s < i < N`, then
  `fstT V[i] + sndT V[i] ≤ (M + 1) ^ i` for every `i < N`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularSolve

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## One product term and the two partial sums -/

/-- The positive part of the product of the signed cell `T[i][s]` and the signed entry `W[s]`. -/
def productPos (T W i s : PTm n) : PTm n :=
  fstT (cell T i s) * fstT (entry W s) + sndT (cell T i s) * sndT (entry W s)

/-- The negative part of the product of the signed cell `T[i][s]` and the signed entry `W[s]`. -/
def productNeg (T W i s : PTm n) : PTm n :=
  fstT (cell T i s) * sndT (entry W s) + sndT (cell T i s) * fstT (entry W s)

ipra_subst productPos [subst_cell, subst_entry]
ipra_subst productNeg [subst_cell, subst_entry]

/-- The summand of the positive part; the data is `pairT T (pairT W i)`. -/
def posBody : PTm 2 := productPos (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The summand of the negative part; the data is `pairT T (pairT W i)`. -/
def negBody : PTm 2 := productNeg (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The data of the two partial sums of row `i`. -/
def rowData (T W i : PTm n) : PTm n := pairT T (pairT W i)

ipra_subst rowData [subst_pairT]

theorem pos_body_at (T W i s : PTm n) :
    Γ ⊢[PRAAx] inst2 posBody s (rowData T W i) ≐ productPos T W i s := by
  simp only [posBody, rowData, inst2, subst_productPos, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) T (pairT W i)
  ipra_congr (productPos (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T (pairT W i), tail.fstE, tail.sndE, .eqRefl s] using [subst_productPos]

theorem neg_body_at (T W i s : PTm n) :
    Γ ⊢[PRAAx] inst2 negBody s (rowData T W i) ≐ productNeg T W i s := by
  simp only [negBody, rowData, inst2, subst_productNeg, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) T (pairT W i)
  ipra_congr (productNeg (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T (pairT W i), tail.fstE, tail.sndE, .eqRefl s] using [subst_productNeg]

/-- The positive part of `Σ_{s < i} T[i][s] · W[s]`. -/
def lowerPos (T W i : PTm n) : PTm n := ap2 (sumF posBody) i (rowData T W i)

/-- The negative part of `Σ_{s < i} T[i][s] · W[s]`. -/
def lowerNeg (T W i : PTm n) : PTm n := ap2 (sumF negBody) i (rowData T W i)

ipra_subst lowerPos [subst_ap2, subst_rowData]
ipra_subst lowerNeg [subst_ap2, subst_rowData]

/-- The two partial sums of row `i` depend only on the entries of `W` above `i`. The entry
hypothesis is a derivation under the index binder. -/
theorem lower_congr (T W W' i : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      entry (Syn.shift W) (var 0) ≐ entry (Syn.shift W') (var 0))) :
    Γ ⊢[PRAAx] (lowerPos T W i ≐ lowerPos T W' i) ⋏ (lowerNeg T W i ≐ lowerNeg T W' i) := by
  have same : lt (var 0) (Syn.shift i) :: Γ.map Fm.shift ⊢[PRAAx]
      entry (Syn.shift W) (var 0) ≐ entry (Syn.shift W') (var 0) := .impE h.allOpen.wk Prf.hyp0
  refine .andI (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))) (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  · have terms : lt (var 0) (Syn.shift i) :: Γ.map Fm.shift ⊢[PRAAx]
        productPos (Syn.shift T) (Syn.shift W) (Syn.shift i) (var 0) ≐
          productPos (Syn.shift T) (Syn.shift W') (Syn.shift i) (var 0) := by
      unfold productPos
      exact congrAdd (congrMul (.eqRefl _) (congrFst same)) (congrMul (.eqRefl _) (congrSnd same))
    simpa only [Syn.shift, subst_rowData] using
      (pos_body_at _ _ _ _).eqTrans (terms.eqTrans (pos_body_at _ _ _ _).eqSymm)
  · have terms : lt (var 0) (Syn.shift i) :: Γ.map Fm.shift ⊢[PRAAx]
        productNeg (Syn.shift T) (Syn.shift W) (Syn.shift i) (var 0) ≐
          productNeg (Syn.shift T) (Syn.shift W') (Syn.shift i) (var 0) := by
      unfold productNeg
      exact congrAdd (congrMul (.eqRefl _) (congrSnd same)) (congrMul (.eqRefl _) (congrFst same))
    simpa only [Syn.shift, subst_rowData] using
      (neg_body_at _ _ _ _).eqTrans (terms.eqTrans (neg_body_at _ _ _ _).eqSymm)

/-! ## One entry and one sweep -/

/-- The normalized signed pair of `[i = j] - Σ_{s < i} T[i][s] · W[s]`. -/
def solved (T W i j : PTm n) : PTm n :=
  pairT (monus (eqb i j + lowerNeg T W i) (lowerPos T W i))
    (monus (lowerPos T W i) (eqb i j + lowerNeg T W i))

ipra_subst solved [subst_pairT, subst_lowerPos, subst_lowerNeg, eqb]

theorem solved_congr (T W W' i j : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      entry (Syn.shift W) (var 0) ≐ entry (Syn.shift W') (var 0))) :
    Γ ⊢[PRAAx] solved T W i j ≐ solved T W' i j := by
  have sums := lower_congr T W W' i h
  unfold solved
  exact congrPairT (congrMonus (congrAdd (.eqRefl _) sums.andE₂) sums.andE₁)
    (congrMonus sums.andE₁ (congrAdd (.eqRefl _) sums.andE₂))

/-- The entry of a sweep; the data is `pairT T (pairT W j)`. -/
def sweepBody : PTm 2 := solved (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

/-- Recompute every entry below `N` from the entries of `W` above it. -/
def sweep (T W N j : PTm n) : PTm n := sequence sweepBody N (pairT T (pairT W j))

ipra_subst sweep [subst_sequence, subst_pairT]

theorem sweep_at (T W N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (sweep T W N j) i ≐ solved T W i j := by
  refine (sequence_decode sweepBody hi (x := pairT T (pairT W j))).eqTrans ?_
  simp only [sweepBody, inst2, subst_solved, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) T (pairT W j)
  ipra_congr (solved (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T (pairT W j), tail.fstE, .eqRefl i, tail.sndE] using [subst_solved]

/-! ## The iteration -/

private def sweepRec : PR 2 :=
  rec2 zero (sweep (fstT (var 2)) (var 1) (fstT (sndT (var 2))) (sndT (sndT (var 2))))

/-- The sequence after `k` sweeps, starting from the code zero. -/
def sweeps (T N j k : PTm n) : PTm n := ap2 sweepRec k (pairT T (pairT N j))

ipra_subst sweeps [subst_ap2, subst_pairT]

theorem sweeps_succ (T N j k : PTm n) :
    Γ ⊢[PRAAx] sweeps T N j (succ k) ≐ sweep T (sweeps T N j k) N j := by
  have step := rec2_succ (Γ := Γ) zero
    (sweep (fstT (var 2)) (var 1) (fstT (sndT (var 2))) (sndT (sndT (var 2)))) k (pairT T (pairT N j))
  simp only [subst_sweep, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at step
  have tail := snd_pair (Γ := Γ) T (pairT N j)
  have unfolded : Γ ⊢[PRAAx] sweeps T N j (succ k) ≐
      sweep (fstT (pairT T (pairT N j))) (sweeps T N j k) (fstT (sndT (pairT T (pairT N j))))
        (sndT (sndT (pairT T (pairT N j)))) := step
  refine unfolded.eqTrans ?_
  ipra_congr (sweep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T (pairT N j), .eqRefl (sweeps T N j k), tail.fstE, tail.sndE] using [subst_sweep]

/-- The solution column: the sequence after `N` sweeps. -/
def solutionColumn (T N j : PTm n) : PTm n := sweeps T N j N

ipra_subst solutionColumn [subst_sweeps]

/-- After `k + 1` sweeps the entries below `k` are the entries after `k` sweeps. -/
def stable (T N j k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ (lt (var 0) (Syn.shift k) ⟶
    entry (sweeps (Syn.shift T) (Syn.shift N) (Syn.shift j) (succ (Syn.shift k))) (var 0) ≐
      entry (sweeps (Syn.shift T) (Syn.shift N) (Syn.shift j) (Syn.shift k)) (var 0)))

ipra_subst stable [subst_up_shift', subst_lt, subst_entry, subst_sweeps]

private def stableSyntax (T N j k : PTm n) : BFm n :=
  .all N (.imp (.lt (var 0) (Syn.shift k))
    (.eq (entry (sweeps (Syn.shift T) (Syn.shift N) (Syn.shift j) (succ (Syn.shift k))) (var 0))
      (entry (sweeps (Syn.shift T) (Syn.shift N) (Syn.shift j) (Syn.shift k)) (var 0))))

private theorem stable_formula (T N j k : PTm n) : formula (stableSyntax T N j k) = stable T N j k := by
  simp only [stableSyntax, stable, formula, BFm.lt, BFm.le, lt, le]

theorem stable_at (T N j k i : PTm n) (h : Γ ⊢[PRAAx] stable T N j k)
    (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (sweeps T N j (succ k)) i ≐ entry (sweeps T N j k) i := by
  ipra_elim h at i with [hi, hk] using [stable]

private theorem stable_zero (T N j : PTm n) : Γ ⊢[PRAAx] stable T N j zero := by
  unfold stable
  ipra_enter [hi, hk]
  exact lt_zero_absurd _ hk

private theorem stable_succ (T N j k : PTm n) (prev : Γ ⊢[PRAAx] stable T N j k) :
    Γ ⊢[PRAAx] stable T N j (succ k) := by
  unfold stable
  ipra_enter [hi, hk] with [prev] using [subst_stable]
  refine (entry_congr (sweeps_succ _ _ _ _) (.eqRefl _)).eqTrans ((sweep_at _ _ _ _ _ hi).eqTrans
    (.eqTrans ?_ ((entry_congr (sweeps_succ _ _ _ _) (.eqRefl _)).eqTrans (sweep_at _ _ _ _ _ hi)).eqSymm))
  refine solved_congr _ _ _ _ _ ?_
  ipra_enter [hs] with [prev, hi, hk] using [subst_stable]
  exact stable_at _ _ _ _ (var 0) prev (lt_of_lt_of_le hs (le_of_lt hi))
    (lt_of_lt_of_le hs (Order.le_of_lt_succ hk))

theorem stable_all (T N j k : PTm n) : Γ ⊢[PRAAx] stable T N j k := by
  let P := stable (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_stable, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      stable_zero T N j
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_stable, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      stable_succ (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)
        (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (stable_formula (Syn.shift T) (Syn.shift N) (Syn.shift j) (var 0)) h0 hs
  rw [stable_formula] at all
  ipra_elim all at k using [subst_stable]

/-- The entry `i < N` of the solution is computed from the entries of the solution above it. -/
theorem solution_recurrence (T N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (solutionColumn T N j) i ≐ solved T (solutionColumn T N j) i j := by
  let k := pred N
  have hN : Γ ⊢[PRAAx] N ≐ succ k :=
    .orE (zero_or_succ N) (lt_zero_absurd _ (lt_congr (.eqRefl _) Prf.hyp0 hi.wk)) Prf.hyp0
  have ik : Γ ⊢[PRAAx] le i k := Order.le_of_lt_succ (lt_congr (.eqRefl _) hN hi)
  have last : Γ ⊢[PRAAx] solutionColumn T N j ≐ sweeps T N j (succ k) := by
    unfold solutionColumn
    ipra_congr (sweeps (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl T, .eqRefl N, .eqRefl j, hN] using [subst_sweeps]
  have read : Γ ⊢[PRAAx] entry (solutionColumn T N j) i ≐ solved T (sweeps T N j k) i j :=
    (entry_congr last (.eqRefl _)).eqTrans
      ((entry_congr (sweeps_succ T N j k) (.eqRefl _)).eqTrans (sweep_at T _ N j i hi))
  refine read.eqTrans (solved_congr _ _ _ _ _ ?_)
  ipra_enter [hs] with [hi, ik, last]
  exact (stable_at _ _ _ _ (var 0) (stable_all _ _ _ _) (lt_of_lt_of_le hs (le_of_lt hi))
    (lt_of_lt_of_le hs ik)).eqSymm.eqTrans (entry_congr last.eqSymm (.eqRefl _))

/-- The recurrence in natural numbers: `fstT V[i] + P = [i = j] + Q + sndT V[i]`, where `P` and `Q`
are the positive and the negative part of `Σ_{s < i} T[i][s] · V[s]`. -/
theorem solution_balance (T N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] fstT (entry (solutionColumn T N j) i) + lowerPos T (solutionColumn T N j) i ≐
      eqb i j + lowerNeg T (solutionColumn T N j) i + sndT (entry (solutionColumn T N j) i) := by
  let V := solutionColumn T N j
  let a := eqb i j + lowerNeg T V i
  let b := lowerPos T V i
  have read : Γ ⊢[PRAAx] entry V i ≐ pairT (monus a b) (monus b a) := solution_recurrence T N j i hi
  have p := natEq read.fstE
  have q := natEq read.sndE
  have m := natEq (monus_max (Γ := Γ) a b)
  change Γ ⊢[PRAAx] fstT (entry V i) + b ≐ a + sndT (entry V i)
  apply deriveNat
  simp only [Q.mk_add, map_add] at m ⊢
  linear_combination p + m - q

/-! ## The size of the solution -/

/-- The sum of the two parts of the signed entry `W[s]`. -/
def magnitude (W s : PTm n) : PTm n := fstT (entry W s) + sndT (entry W s)

ipra_subst magnitude [subst_entry]

/-- The summand of `massBelow`; the data is the sequence. -/
def magBody : PTm 2 := magnitude (var 1) (var 0)

theorem mag_body_at (W s : PTm n) : inst2 magBody s W = magnitude W s := by
  simp only [magBody, inst2, subst_magnitude, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The sum of the magnitudes of the entries of `W` above `i`. -/
def massBelow (W i : PTm n) : PTm n := ap2 (sumF magBody) i W

ipra_subst massBelow [subst_ap2]

theorem mass_below_succ (W i : PTm n) :
    Γ ⊢[PRAAx] massBelow W (succ i) ≐ massBelow W i + magnitude W i := by
  have step := sum_succ' (Γ := Γ) magBody i W
  rw [mag_body_at] at step
  exact step

/-- A sum of terms that are each at most `K` times the corresponding term of another sum is at
most `K` times the other sum. -/
theorem sum_le_scaled (f g : PTm 2) (x y N K : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift K * inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (K * ap2 (sumF g) N y) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift K * ap2 (sumF g) (var 0) (Syn.shift y))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · simpa [P] using le_congr (sum_zero (Γ := Γ) f x).eqSymm
        ((congrMul (.eqRefl K) (sum_zero g y)).eqTrans (mul_zero K)).eqSymm (le_refl zero)
    · simp only [P, subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      exact .impI (le_congr (sum_succ' f (var 0) _).eqSymm
        ((congrMul (.eqRefl _) (sum_succ' g (var 0) _)).eqTrans (mul_add _ _ _)).eqSymm
        (add_le_add₂ Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)))
  simpa [P] using atBound

/-- The cells of row `i` of `T` to the left of the diagonal have magnitude at most `M`. -/
def rowBounded (T i M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift i) ⟶
    le (fstT (cell (Syn.shift T) (Syn.shift i) (var 0)) + sndT (cell (Syn.shift T) (Syn.shift i) (var 0)))
      (Syn.shift M))

/-- The cells of `T` strictly below the diagonal, in the first `N` rows, have magnitude at most
`M`. -/
def lowerBounded (T N M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ rowBounded (Syn.shift T) (var 0) (Syn.shift M))

ipra_subst rowBounded [subst_up_shift', subst_lt, subst_le, subst_cell]
ipra_subst lowerBounded [subst_up_shift', subst_lt, subst_rowBounded]

theorem lower_bounded_at (T N M i : PTm n) (h : Γ ⊢[PRAAx] lowerBounded T N M)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] rowBounded T i M := by
  ipra_elim h at i with [hi] using [lowerBounded]

/-- The two partial sums of a bounded row are together at most `M` times the mass above the row. -/
theorem lower_sum_le (T W i M : PTm n) (h : Γ ⊢[PRAAx] rowBounded T i M) :
    Γ ⊢[PRAAx] le (lowerPos T W i + lowerNeg T W i) (M * massBelow W i) := by
  have split := sum_add (Γ := Γ) posBody negBody i (rowData T W i)
  refine le_congr split (.eqRefl _)
    (sum_le_scaled (addBody posBody negBody) magBody (rowData T W i) W i M (.allI (.impI ?_)))
  have row : lt (var 0) (Syn.shift i) :: Γ.map Fm.shift ⊢[PRAAx]
      le (fstT (cell (Syn.shift T) (Syn.shift i) (var 0)) + sndT (cell (Syn.shift T) (Syn.shift i) (var 0)))
        (Syn.shift M) := by
    unfold rowBounded at h
    exact .impE h.allOpen.wk Prf.hyp0
  have bound : lt (var 0) (Syn.shift i) :: Γ.map Fm.shift ⊢[PRAAx]
      le (productPos (Syn.shift T) (Syn.shift W) (Syn.shift i) (var 0) +
          productNeg (Syn.shift T) (Syn.shift W) (Syn.shift i) (var 0))
        (Syn.shift M * magnitude (Syn.shift W) (var 0)) := by
    unfold productPos productNeg magnitude
    exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul row (le_refl _))
  rw [inst2_addBody, mag_body_at]
  simpa only [Syn.shift, subst_rowData] using
    le_congr (congrAdd (pos_body_at _ _ _ _) (neg_body_at _ _ _ _)).eqSymm (.eqRefl _) bound

theorem solved_magnitude_le (T W i j : PTm n) :
    Γ ⊢[PRAAx] le (fstT (solved T W i j) + sndT (solved T W i j))
      (eqb i j + (lowerPos T W i + lowerNeg T W i)) := by
  unfold solved
  exact le_congr (congrAdd (fst_pair _ _) (snd_pair _ _)).eqSymm (by ipra_ring)
    (add_le_add₂ (Common.monus_le_self _ _) (Common.monus_le_self _ _))

/-- Every entry below `N` has magnitude at most one plus `M` times the mass above it. -/
def massControlled (W N M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    le (magnitude (Syn.shift W) (var 0)) (one + Syn.shift M * massBelow (Syn.shift W) (var 0)))

ipra_subst massControlled [subst_up_shift', subst_lt, subst_le, subst_magnitude, subst_massBelow]

theorem mass_controlled_at (W N M i : PTm n) (h : Γ ⊢[PRAAx] massControlled W N M)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] le (magnitude W i) (one + M * massBelow W i) := by
  ipra_elim h at i with [hi] using [massControlled]

private theorem geometric_step (W M m : PTm n)
    (term : Γ ⊢[PRAAx] le (magnitude W m) (one + M * massBelow W m))
    (ih : Γ ⊢[PRAAx] le (one + M * massBelow W m) (pw (succ M) m)) :
    Γ ⊢[PRAAx] le (one + M * massBelow W (succ m)) (pw (succ M) (succ m)) := by
  have left : Γ ⊢[PRAAx] (one + M * massBelow W m) + M * magnitude W m ≐ one + M * massBelow W (succ m) := by
    ipra_lc -𝔞 M * natEq (mass_below_succ (Γ := Γ) W m)
  have right : Γ ⊢[PRAAx] (one + M * massBelow W m) + M * (one + M * massBelow W m) ≐
      (one + M * massBelow W m) * succ M := by ipra_ring
  exact le_trans (le_congr left right (add_le_add₂ (le_refl _) (Common.mul_le_mul (le_refl M) term)))
    (le_congr (.eqRefl _) (pw_succ (succ M) m).eqSymm (Common.mul_le_mul ih (le_refl (succ M))))

/-- Under `massControlled`, one plus `M` times the mass above `i` is at most `(M + 1) ^ i`. -/
theorem geometric_mass (W N M i : PTm n) (h : Γ ⊢[PRAAx] massControlled W N M)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (one + M * massBelow W i) (pw (succ M) i) := by
  ipra_qfind_upto i with (le (one + Syn.shift M * massBelow (Syn.shift W) (var 0))
    (pw (succ (Syn.shift M)) (var 0))) (le_QF _ _) [subst_le, subst_massBelow, pw, subst_ap2]
  · have start : Γ ⊢[PRAAx] one + M * massBelow W zero ≐ one :=
      (congrAdd (.eqRefl _) ((congrMul (.eqRefl M) (sum_zero magBody W)).eqTrans (mul_zero M))).eqTrans
        (add_zero _)
    exact le_congr start.eqSymm (pw_zero _).eqSymm (le_refl one)
  · ipra_step [ih, hlt] with [h, hi] using [subst_massControlled, subst_massBelow, pw, subst_ap2]
    exact geometric_step _ _ _ (mass_controlled_at _ _ _ _ h (lt_of_lt_of_le hlt hi)) ih

/-- An entry of the solution has magnitude at most one plus `M` times the mass above it. -/
theorem solution_entry_le (T N j M i : PTm n) (hb : Γ ⊢[PRAAx] rowBounded T i M)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (magnitude (solutionColumn T N j) i) (one + M * massBelow (solutionColumn T N j) i) := by
  have read := solution_recurrence T N j i hi
  exact le_trans (le_congr (congrAdd (congrFst read) (congrSnd read)).eqSymm (.eqRefl _)
      (solved_magnitude_le T (solutionColumn T N j) i j))
    (add_le_add₂ (Common.eqb_le_one i j) (lower_sum_le T (solutionColumn T N j) i M hb))

theorem solution_mass_controlled (T N j M : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M) :
    Γ ⊢[PRAAx] massControlled (solutionColumn T N j) N M := by
  unfold massControlled
  ipra_enter [hi] with [hb] using [subst_lowerBounded, subst_solutionColumn]
  exact solution_entry_le _ _ _ _ (var 0) (lower_bounded_at _ _ _ (var 0) hb hi) hi

/-- If the cells of `T` strictly below the diagonal have magnitude at most `M`, the entry `i < N`
of the solution has magnitude at most `(M + 1) ^ i`. -/
theorem solution_magnitude_le (T N j M i : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (magnitude (solutionColumn T N j) i) (pw (succ M) i) :=
  le_trans (mass_controlled_at _ N M i (solution_mass_controlled T N j M hb) hi)
    (geometric_mass _ N M i (solution_mass_controlled T N j M hb) (le_of_lt hi))

/-- Every entry of the solution has magnitude at most `(M + 1) ^ (N - 1)`. -/
theorem solution_magnitude_le_cap (T N j M i : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (magnitude (solutionColumn T N j) i) (pw (succ M) (pred N)) := by
  have hN : Γ ⊢[PRAAx] N ≐ succ (pred N) :=
    .orE (zero_or_succ N) (lt_zero_absurd _ (lt_congr (.eqRefl _) Prf.hyp0 hi.wk)) Prf.hyp0
  exact le_trans (solution_magnitude_le T N j M i hb hi)
    (pw_le_pw_exp (Common.one_le_succ M) (Order.le_of_lt_succ (lt_congr (.eqRefl _) hN hi)))

/-- Both parts of every entry of the solution are at most `(M + 1) ^ (N - 1)`. -/
theorem solution_parts_le (T N j M i : PTm n) (hb : Γ ⊢[PRAAx] lowerBounded T N M)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (fstT (entry (solutionColumn T N j) i)) (pw (succ M) (pred N)) ⋏
      le (sndT (entry (solutionColumn T N j) i)) (pw (succ M) (pred N)) := by
  have cap := solution_magnitude_le_cap T N j M i hb hi
  exact .andI (le_trans (le_add_right _ _) cap) (le_trans (le_add_left _ _) cap)

/-! ## The full row sums for a unitriangular table -/

/-- The cells of row `i` of `T` to the right of the diagonal, in the first `N` columns, are signed
pairs of the integer zero. -/
def rowUpperZero (T N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ (lt (Syn.shift i) (var 0) ⟶
    fstT (cell (Syn.shift T) (Syn.shift i) (var 0)) ≐ sndT (cell (Syn.shift T) (Syn.shift i) (var 0))))

ipra_subst rowUpperZero [subst_up_shift', subst_lt, subst_cell]

theorem row_upper_zero_at (T N i s : PTm n) (h : Γ ⊢[PRAAx] rowUpperZero T N i)
    (hs : Γ ⊢[PRAAx] lt s N) (his : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] fstT (cell T i s) ≐ sndT (cell T i s) := by
  ipra_elim h at s with [hs, his] using [rowUpperZero]

/-- A cell of the integer zero contributes equal positive and negative parts. -/
theorem product_of_zero (T W i s : PTm n) (z : Γ ⊢[PRAAx] fstT (cell T i s) ≐ sndT (cell T i s)) :
    Γ ⊢[PRAAx] productPos T W i s ≐ productNeg T W i s := by
  unfold productPos productNeg
  exact (congrAdd (congrMul z (.eqRefl _)) (congrMul z.eqSymm (.eqRefl _))).eqTrans (add_comm _ _)

/-- A cell of the integer one contributes the entry itself. -/
theorem product_of_one (T W i s : PTm n) (d : Γ ⊢[PRAAx] fstT (cell T i s) ≐ succ (sndT (cell T i s))) :
    Γ ⊢[PRAAx] productPos T W i s + sndT (entry W s) ≐ productNeg T W i s + fstT (entry W s) := by
  unfold productPos productNeg
  have e := natEq d
  apply deriveNat
  ipra_simps
  linear_combination (𝔞(fstT (entry W s)) - 𝔞(sndT (entry W s))) * e

/-- For a row with unit diagonal cell and zero cells to the right of the diagonal, the product of
the row with the solution column is the unit vector entry: the positive part of
`Σ_{s < N} T[i][s] · V[s]` is `[i = j]` plus its negative part. -/
theorem solution_row_identity (T N j i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (diag : Γ ⊢[PRAAx] fstT (cell T i i) ≐ succ (sndT (cell T i i)))
    (upper : Γ ⊢[PRAAx] rowUpperZero T N i) :
    Γ ⊢[PRAAx] ap2 (sumF posBody) N (rowData T (solutionColumn T N j) i) ≐
      eqb i j + ap2 (sumF negBody) N (rowData T (solutionColumn T N j) i) := by
  let V := solutionColumn T N j
  let data := rowData T V i
  let K := monus N (succ i)
  let tailP := ap2 (sumF (offB posBody)) K (pairT (succ i) data)
  let tailQ := ap2 (sumF (offB negBody)) K (pairT (succ i) data)
  have hN : Γ ⊢[PRAAx] N ≐ succ i + K := eq_add_of_le hi
  have splitP : Γ ⊢[PRAAx] ap2 (sumF posBody) N data ≐
      lowerPos T V i + productPos T V i i + tailP :=
    (congrAp2 (sumF posBody) hN (.eqRefl data)).eqTrans ((sum_split posBody (succ i) K data).eqTrans
      (congrAdd ((sum_succ' posBody i data).eqTrans (congrAdd (.eqRefl _) (pos_body_at T V i i))) (.eqRefl _)))
  have splitQ : Γ ⊢[PRAAx] ap2 (sumF negBody) N data ≐
      lowerNeg T V i + productNeg T V i i + tailQ :=
    (congrAp2 (sumF negBody) hN (.eqRefl data)).eqTrans ((sum_split negBody (succ i) K data).eqTrans
      (congrAdd ((sum_succ' negBody i data).eqTrans (congrAdd (.eqRefl _) (neg_body_at T V i i))) (.eqRefl _)))
  have tails : Γ ⊢[PRAAx] tailP ≐ tailQ := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk] with [hN, upper] using [subst_rowUpperZero, subst_rowData, subst_solutionColumn, K, data, V]
    let s := succ (Syn.shift i) + var 0
    have below := lt_congr (.eqRefl _) hN.eqSymm
      (LeanProofs.IPRA.Foundations.SequenceComposition.add_lt_left (succ (Syn.shift i)) hk)
    have z := row_upper_zero_at _ _ _ s upper below (le_add_right _ _)
    exact (inst2_offB_pair posBody _ _ _).eqTrans ((pos_body_at _ _ _ _).eqTrans
      ((product_of_zero _ _ _ _ z).eqTrans ((neg_body_at _ _ _ _).eqSymm.eqTrans
        (inst2_offB_pair negBody _ _ _).eqSymm)))
  have balance : Γ ⊢[PRAAx] fstT (entry V i) + lowerPos T V i ≐
      eqb i j + lowerNeg T V i + sndT (entry V i) := solution_balance T N j i hi
  have unit := product_of_one T V i i diag
  change Γ ⊢[PRAAx] ap2 (sumF posBody) N data ≐ eqb i j + ap2 (sumF negBody) N data
  ipra_lc natEq splitP - natEq splitQ + natEq balance + natEq unit + natEq tails

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionTriangularSolve
