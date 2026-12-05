import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricMomentRecurrence
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricMoments

/-! An explicit error for removing the far endpoint from the original
two signed prime-column recurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeEndpointBound

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge crossing crossing_le crossing_at geometric_column_summand
  prime_entry_at_boundary positiveBody negativeBody)
open GeometricMomentBoundary (Geometry primeGeometry column weightBody indexPower exponentAt pointwiseProduct)
open GeometricMomentRecurrence (lowerPowerMatrix prime_column_recurrence)
open SignedGammaGeometricMoments (endpointNumerator endpoint_numerator_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared terminal numerator of each active prime contribution is at
most `1/P` of its common scale. The inactive case has an empty suffix. -/
theorem prime_terminal_bound (grid : Grid) (endRow p : PTm 1) (x P : PTm n)
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid endRow p) x) (scalarAt endRow x))
    (budget : Γ ⊢[PRAAx] le
      (P*(fact (succ (scalarAt grid.order x))*pw (succ (scalarAt grid.denominator x))
        (succ (succ (scalarAt grid.order x))))) (scalarAt endRow x)) :
    let h := primeHinge grid endRow p
    let N := scalarAt endRow x
    let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
    let D := num 9*pw A N
    Γ ⊢[PRAAx] le (P*inst2 (positiveBody h) N x) D ⋏ le (P*inst2 (negativeBody h) N x) D := by
  intro h N A D
  let S := scalarAt grid.denominator x
  let U := scalarAt h.largeBase x
  let V := scalarAt h.smallBase x
  let q := scalarAt p x
  let k := scalarAt grid.order x
  let W := endpointNumerator k S N
  let E := pw A (monus N N)
  have e : Γ ⊢[PRAAx] E ≐ one := (congrAp2 powF (monus_self N) (.eqRefl _)).eqTrans (pw_zero A)
  have hPower (T : PTm n) : Γ ⊢[PRAAx] pw (S*T) N ≐ pw S N*pw T N := pw_mul_bases S T N
  have columns := geometric_column_summand (Γ := Γ) grid endRow p N x
  have pos : Γ ⊢[PRAAx] inst2 (positiveBody h) N x ≐ W*pw U N :=
    columns.andE₁.eqTrans ((congrMul (.eqRefl _)
      (congrMul (congrMul (.eqRefl _) (hPower U)) e)).eqTrans
        (by dsimp only [W,endpointNumerator]; ipra_ring))
  have neg : Γ ⊢[PRAAx] inst2 (negativeBody h) N x ≐ W*(q*pw V N) :=
    columns.andE₂.eqTrans ((congrMul (.eqRefl _)
      (congrMul (congrMul (.eqRefl _) (hPower V)) e)).eqTrans
        (by dsimp only [W,endpointNumerator]; ipra_ring))
  have pay : Γ ⊢[PRAAx] le (P*W) (num 9*pw (succ S) N) :=
    endpoint_numerator_bound grid endRow grid.order x P budget
  have scale : Γ ⊢[PRAAx] num 9*pw (succ S) N*pw U N ≐ D :=
    ((mul_assoc _ _ _)).eqTrans (congrMul (.eqRefl _) (pw_mul_bases (succ S) U N).eqSymm)
  have top : Γ ⊢[PRAAx] le (P*(W*pw U N)) D :=
    le_congr (mul_assoc P W _ ) scale (mul_le_mul_right (pw U N) pay)
  have capped : Γ ⊢[PRAAx] le (q*pw V N) (pw U N) := prime_entry_at_boundary grid endRow p x active
  refine .andI ?_ ?_
  · exact le_congr (congrMul (.eqRefl _) pos.eqSymm) (.eqRefl _) top
  · exact le_trans (le_congr (congrMul (.eqRefl _) neg.eqSymm) (.eqRefl _)
      (mul_le_mul_left P (mul_le_mul_left W capped))) top

/-- The exact recurrence with the terminal term omitted has a
one-sided error of at most `9*A^(N+1)/P` in cleared units. -/
theorem prime_column_recurrence_without_terminal
    (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x P : PTm n)
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid endRow p) x) (scalarAt endRow x))
    (budget : Γ ⊢[PRAAx] le
      (P*(fact (succ (scalarAt grid.order x))*pw (succ (scalarAt grid.denominator x))
        (succ (succ (scalarAt grid.order x))))) (scalarAt endRow x)) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := scalarAt endRow x
    let K := monus N j
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let v := pointwiseProduct (indexPower g) (weightBody g)
    let total := ap2 (sumF (offB (column positive grid endRow p))) K (pairT j x)
    let low := ap2 (sumF (pB (lowerPowerMatrix g))) (scalarAt grid.order x) (pairT K x)
    let lhs := monus A B*total
    let rhs := B*low+A*inst2 v zero x
    Γ ⊢[PRAAx] le (P*lhs) (P*rhs) ⋏ le (P*rhs) (P*lhs+A*(num 9*pw A N)) := by
  intro h j N K g A B v total low lhs rhs
  let far := inst2 v K x
  have equal : Γ ⊢[PRAAx] lhs+A*far ≐ rhs :=
    prime_column_recurrence positive grid endRow p x
  have endIndex : Γ ⊢[PRAAx] j+K ≐ N := (eq_add_of_le (crossing_le h x)).eqSymm
  have read : Γ ⊢[PRAAx] far ≐ inst2 (column positive grid endRow p) N x :=
    (GeometricMomentBoundary.prime_suffix_row positive grid endRow p K x).eqSymm.eqTrans
      ((inst2_offB_pair (column positive grid endRow p) K j x).eqTrans
        (congrInst2 _ endIndex (.eqRefl _)))
  have hA : A = succ (scalarAt grid.denominator x)*scalarAt h.largeBase x := by
    simp only [A,g,h,primeGeometry,scalarAt,PTm.subst_mul,PTm.subst_succ]
  have scaled : Γ ⊢[PRAAx] le (P*far) (num 9*pw A N) := by
    rw [hA]
    have pair := prime_terminal_bound (Γ := Γ) grid endRow p x P active budget
    have changeRow := congrMul (.eqRefl P) read.eqSymm
    cases positive
    · exact le_congr changeRow (.eqRefl _) pair.andE₂
    · exact le_congr changeRow (.eqRefl _) pair.andE₁
  have lower : Γ ⊢[PRAAx] le lhs rhs := le_congr (.eqRefl _) equal (le_add_right lhs (A*far))
  have upper : Γ ⊢[PRAAx] P*rhs ≐ P*lhs+A*(P*far) :=
    (congrMul (.eqRefl _) equal.eqSymm).eqTrans (by ipra_ring)
  exact .andI (mul_le_mul_left P lower)
    (le_congr upper.eqSymm (.eqRefl _) (add_le_add_left (P*lhs) (mul_le_mul_left A scaled)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeEndpointBound
