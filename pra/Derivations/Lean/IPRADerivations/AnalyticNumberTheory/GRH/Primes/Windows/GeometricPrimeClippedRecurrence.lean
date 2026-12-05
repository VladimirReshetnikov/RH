import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeEndpointBound

/-! Combine the two lower-order recurrences at their common denominator
to bound the original clipped prime contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeClippedRecurrence

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge crossing hingeBody sum_hinge_split)
open GeometricMomentBoundary (Geometry primeGeometry column weightBody indexPower pointwiseProduct)
open GeometricMomentRecurrence (lowerPowerMatrix)
open GeometricPrimeEndpointBound (prime_column_recurrence_without_terminal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two lower-order charges and the first-row weights control the
literal clipped hinge sum, with one terminal error for each direction. -/
theorem clipped_moment_bound (grid : Grid) (endRow p : PTm 1) (x P : PTm n)
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid endRow p) x) (scalarAt endRow x))
    (budget : Γ ⊢[PRAAx] le
      (P*(fact (succ (scalarAt grid.order x))*pw (succ (scalarAt grid.denominator x))
        (succ (succ (scalarAt grid.order x))))) (scalarAt endRow x)) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := scalarAt endRow x
    let K := monus N j
    let g (positive : Bool) := primeGeometry positive grid endRow p
    let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
    let B (positive : Bool) := scalarAt (g positive).numeratorBase x
    let gap (positive : Bool) := monus A (B positive)
    let v (positive : Bool) := pointwiseProduct (indexPower (g positive)) (weightBody (g positive))
    let low (positive : Bool) :=
      ap2 (sumF (pB (lowerPowerMatrix (g positive)))) (scalarAt grid.order x) (pairT K x)
    let charge (positive : Bool) := B positive*low positive+A*inst2 (v positive) zero x
    let mass := ap2 (sumF (hingeBody h)) N x
    let lhs := gap true*gap false*mass+gap true*charge false
    let rhs := gap false*charge true
    let D := A*(num 9*pw A N)
    Γ ⊢[PRAAx] le (P*lhs) (P*rhs+gap true*D) ⋏ le (P*rhs) (P*lhs+gap false*D) := by
  intro h j N K g A B gap v low charge mass lhs rhs D
  let suffix (positive : Bool) :=
    ap2 (sumF (offB (column positive grid endRow p))) K (pairT j x)
  have readA (s : Bool) : scalarAt (g s).denominatorBase x = A := by
    simp only [A,g,h,primeGeometry,scalarAt,PTm.subst_mul,PTm.subst_succ]
  have available (s : Bool) : Γ ⊢[PRAAx]
      le (P*(gap s*suffix s)) (P*charge s) ⋏
        le (P*charge s) (P*(gap s*suffix s)+D) := by
    let As := scalarAt (g s).denominatorBase x
    have e := prime_column_recurrence_without_terminal (Γ := Γ) s grid endRow p x P active budget
    change Γ ⊢[PRAAx]
      le (P*(monus As (B s)*suffix s)) (P*(B s*low s+As*inst2 (v s) zero x)) ⋏
      le (P*(B s*low s+As*inst2 (v s) zero x)) (P*(monus As (B s)*suffix s)+As*(num 9*pw As N)) at e
    rw [show As = A from readA s] at e
    exact e
  have bases : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x) := by
    simp only [h,primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  have split : Γ ⊢[PRAAx] mass+suffix false ≐ suffix true :=
    sum_hinge_split h x bases
  let C := P*(gap true*gap false*mass)
  let Z := P*(gap true*gap false*suffix false)
  have balance : Γ ⊢[PRAAx] C+Z ≐ gap false*(P*(gap true*suffix true)) := by
    dsimp only [C,Z]
    ipra_lc 𝔞 P * 𝔞 (gap true) * 𝔞 (gap false) * natEq split
  have addNeg : Γ ⊢[PRAAx] le (P*lhs) (C+Z+gap true*D) := by
    have e := add_le_add_left C (mul_le_mul_left (gap true) (available false).andE₂)
    exact le_congr (by dsimp only [C,lhs]; ipra_ring) (by dsimp only [Z]; ipra_ring) e
  have addPos : Γ ⊢[PRAAx] le (C+Z) (P*rhs) :=
    le_congr balance.eqSymm (by dsimp only [rhs]; ipra_ring)
      (mul_le_mul_left (gap false) (available true).andE₁)
  have upperPos : Γ ⊢[PRAAx] le (P*rhs) (C+Z+gap false*D) := by
    have e := mul_le_mul_left (gap false) (available true).andE₂
    have rhsEq : Γ ⊢[PRAAx] gap false*(P*(gap true*suffix true)+D) ≐ C+Z+gap false*D :=
      (mul_add _ _ _).eqTrans (congrAdd balance.eqSymm (.eqRefl _))
    exact le_congr (by dsimp only [rhs]; ipra_ring) rhsEq e
  have lowerNeg : Γ ⊢[PRAAx] le (C+Z) (P*lhs) := by
    have e := add_le_add_left C (mul_le_mul_left (gap true) (available false).andE₁)
    exact le_congr (by dsimp only [Z]; ipra_ring) (by dsimp only [C,lhs]; ipra_ring) e
  exact .andI (le_trans addNeg (add_le_add_right _ addPos))
    (le_trans upperPos (add_le_add_right _ lowerNeg))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeClippedRecurrence
