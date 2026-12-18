import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleOrder
import IPRADerivations.Foundations.CeilingDivision
import IPRADerivations.Algebra.PolynomialWords.SquarefreeUnits
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeTest

/-! # Exact Green character degrees for squarefree monic polynomial tuples

Combines the multi-place general linear group order `ColumnFrames.survivors_order`
(`|GL(N, p)|^s = staircase(p, N)^s · reduced(p, N)^s`), natural ceiling division
`CeilingDivision.ceilDiv`, and squarefree monic quotient unit divisibility
`SquarefreeUnits.squarefree_tuple_units_mul_quo` (`units p N H ∣ qFactorial p N`,
where `qFactorial` and `reduced` are definitionally identical) to prove exact
natural-number divisibility and ceiling-division evaluation for the Green character
degree of every `s`-place tuple of squarefree monic polynomials over `𝔽_p`. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors)
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase square)
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_exact)
open LeanProofs.IPRA.Algebra.PolynomialWords.QuotientUnits (units unit_bounds field_units)
open LeanProofs.IPRA.Algebra.PolynomialWords.SquarefreeUnits
  (polySquarefree tupleUnitsBody tupleQuoBody tupleUnitsBody_at
   squarefree_units_mul_quo squarefree_tuple_units_mul_quo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Product `∏_{i < s} units p N (W(i, x))` of monic-quotient unit counts across `s` places. -/
def tupleUnitsProd (W : PTm 2) (p N s x : PTm n) : PTm n :=
  ap2 (prodF (tupleUnitsBody W)) s (pairT (pairT p N) x)

/-- Product `∏_{i < s} quo (reduced p N) (units p N (W(i, x)))` of single-place Green degrees. -/
def tupleDegreeProd (W : PTm 2) (p N s x : PTm n) : PTm n :=
  ap2 (prodF (tupleQuoBody W)) s (pairT (pairT p N) x)

ipra_subst tupleUnitsProd [subst_ap2]
ipra_subst tupleDegreeProd [subst_ap2]

/-- Factor `tupleOrder p N s` into staircase and `Q`-factorial powers. -/
theorem tupleOrder_split (p N s : PTm n) :
    Γ ⊢[PRAAx] tupleOrder p N s ≐ pw (staircase p N) s * pw (reduced p N) s := by
  unfold tupleOrder
  ipra_pow_eq

/-- Every `s`-place product of monic-quotient unit counts `< p^N` (`p ≥ 2`, `N ≥ 1`) is positive. -/
theorem tupleUnitsProd_pos (W : PTm 2) {p N s x : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) (hN1 : Γ ⊢[PRAAx] le one N)
    (hW_lt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 W (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift N)))) :
    Γ ⊢[PRAAx] le one (tupleUnitsProd W p N s x) := by
  unfold tupleUnitsProd
  ipra_induct_upto s using [subst_ap2, subst_pairT]
  · exact le_congr (.eqRefl one) (prod_zero _ _).eqSymm (le_refl one)
  · ipra_step [ih, hj] with [hp2, hN1] using [subst_ap2, subst_pairT]
    ipra_scope j sh Δ shifting [p, N, x]
    have hWj : Δ ⊢[PRAAx] lt (inst2 W j x') (pw p' N') := hW_lt.allOpen.wk.wk.impE hj
    have hu_pos : Δ ⊢[PRAAx] le one (units p' N' (inst2 W j x')) :=
      (unit_bounds p' N' (inst2 W j x') (.andI hp2 (.andI hN1 hWj))).andE₁
    have hstep : Δ ⊢[PRAAx] ap2 (prodF (tupleUnitsBody W)) (succ j) (pairT (pairT p' N') x') ≐
        ap2 (prodF (tupleUnitsBody W)) j (pairT (pairT p' N') x') * units p' N' (inst2 W j x') :=
      (prod_succ (tupleUnitsBody W) j (pairT (pairT p' N') x')).eqTrans
        (congrMul (.eqRefl _) (tupleUnitsBody_at W p' N' x' j))
    exact le_congr (.eqRefl one) hstep.eqSymm (Common.one_le_mul _ _ ih hu_pos)

/-- For any `s`-indexed family `W(i, x)` of squarefree monic polynomials `< p^N` over a prime
`p` (`N ≥ 1`), the `s`-place `GL(N, p)` group order `survivors p N s` factors as
`pw (staircase p N) s * tupleUnitsProd W p N s x * tupleDegreeProd W p N s x`. -/
theorem survivors_squarefree_factor (W : PTm 2) {p N s x : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hN1 : Γ ⊢[PRAAx] le one N)
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 W (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift N)) ⋏
        polySquarefree (Syn.shift p) (Syn.shift N) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] survivors p N s ≐
      pw (staircase p N) s * tupleUnitsProd W p N s x * tupleDegreeProd W p N s x := by
  have hpc := le_congr (.eqRefl one) (test_of_prime hp).eqSymm (le_refl one)
  have hqF := squarefree_tuple_units_mul_quo W hpc hN1 hW
  exact (survivors_order s hp hN1).eqTrans
    ((tupleOrder_split p N s).eqTrans
      ((congrMul (.eqRefl (pw (staircase p N) s)) hqF).eqTrans
        (mul_assoc (pw (staircase p N) s)
          (tupleUnitsProd W p N s x) (tupleDegreeProd W p N s x)).eqSymm))

/-- Exact evaluation of the ceiling-divided `s`-place Green character degree on any
`s`-tuple of squarefree monic polynomials `< p^N` over a prime `p` (`N ≥ 1`). -/
theorem squarefree_green_degree_exact (W : PTm 2) {p N s x : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hN1 : Γ ⊢[PRAAx] le one N)
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 W (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift N)) ⋏
        polySquarefree (Syn.shift p) (Syn.shift N) (inst2 W (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ceilDiv (survivors p N s) (pw (staircase p N) s * tupleUnitsProd W p N s x) ≐
      tupleDegreeProd W p N s x := by
  have hW_lt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 W (var 0) (Syn.shift x)) (pw (Syn.shift p) (Syn.shift N))) :=
    .allI (.impI (hW.allOpen.wk.impE Prf.hyp0).andE₁)
  have hstair_pos := pw_one_le (square p N (le_trans Common.one_le_two hp.andE₁)).andE₁ s
  have hden_pos := Common.one_le_mul _ _ hstair_pos (tupleUnitsProd_pos W hp.andE₁ hN1 hW_lt)
  exact ceilDiv_exact _ _ _ hden_pos (survivors_squarefree_factor W hp hN1 hW)

/-- Single-place (`s = 1`) group-order factorization for any squarefree monic polynomial
`H < p^N` over a prime `p` (`N ≥ 1`). -/
theorem survivors_single_squarefree {p N H : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hN1 : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] lt H (pw p N)) (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] survivors p N one ≐
      staircase p N * units p N H * quo (reduced p N) (units p N H) := by
  have hpc := le_congr (.eqRefl one) (test_of_prime hp).eqSymm (le_refl one)
  have hmul := squarefree_units_mul_quo hpc hN1 hH hsqf
  exact (order hp hN1).eqTrans
    ((congrMul (.eqRefl (staircase p N)) hmul).eqTrans
      (mul_assoc (staircase p N) (units p N H) (quo (reduced p N) (units p N H))).eqSymm)

/-- Single-place (`s = 1`) exact Green character degree for any squarefree monic polynomial
`H < p^N` over a prime `p` (`N ≥ 1`). -/
theorem single_squarefree_green_degree {p N H : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hN1 : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] lt H (pw p N)) (hsqf : Γ ⊢[PRAAx] polySquarefree p N H) :
    Γ ⊢[PRAAx] ceilDiv (survivors p N one) (staircase p N * units p N H) ≐
      quo (reduced p N) (units p N H) := by
  have hstair_pos := (square p N (le_trans Common.one_le_two hp.andE₁)).andE₁
  have hu_pos := (unit_bounds p N H (.andI hp.andE₁ (.andI hN1 hH))).andE₁
  exact ceilDiv_exact _ _ _ (Common.one_le_mul _ _ hstair_pos hu_pos)
    (survivors_single_squarefree hp hN1 hH hsqf)

/-- For any irreducible monic polynomial `WordField.valid p N H` over a prime `p`,
both `quo (reduced p N) (units p N H)` and the ceiling-divided Green degree equal
`reduced p (pred N) = ∏_{j=1}^{N-1} (p^j − 1)`. -/
theorem single_irreducible_green_degree {p N H : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hv : Γ ⊢[PRAAx] WordField.valid p N H) :
    Γ ⊢[PRAAx] (quo (reduced p N) (units p N H) ≐ reduced p (pred N)) ⋏
      (ceilDiv (survivors p N one) (staircase p N * units p N H) ≐ reduced p (pred N)) := by
  have hN1 := hv.andE₂.andE₁
  have hH := hv.andE₂.andE₂.andE₁
  have hu := field_units hv
  have hu_pos := Common.pos_of_one_le (unit_bounds p N H (.andI hp.andE₁ (.andI hN1 hH))).andE₁
  have hred : Γ ⊢[PRAAx] reduced p N ≐ units p N H * reduced p (pred N) :=
    (reduced_last p hN1).eqTrans ((mul_comm _ _).eqTrans (congrMul hu.eqSymm (.eqRefl _)))
  have hquo := Division.quo_eq_mul hu_pos hred
  have hstair_pos := (square p N (le_trans Common.one_le_two hp.andE₁)).andE₁
  have hden_pos := Common.one_le_mul _ _ hstair_pos
    (unit_bounds p N H (.andI hp.andE₁ (.andI hN1 hH))).andE₁
  have hsurv : Γ ⊢[PRAAx] survivors p N one ≐
      (staircase p N * units p N H) * reduced p (pred N) :=
    (order_last hp hN1).eqTrans
      (congrMul (congrMul (.eqRefl (staircase p N)) hu.eqSymm) (.eqRefl (reduced p (pred N))))
  exact .andI hquo (ceilDiv_exact _ _ _ hden_pos hsurv)

#print axioms tupleOrder_split
#print axioms tupleUnitsProd_pos
#print axioms survivors_squarefree_factor
#print axioms squarefree_green_degree_exact
#print axioms survivors_single_squarefree
#print axioms single_squarefree_green_degree
#print axioms single_irreducible_green_degree

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
