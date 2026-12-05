import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule

/-! Exponential terminal control on the literal clipped geometric grid.
The actual terminal cutoff pays the extra prime multiplier of the
negative entry. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GeometricMomentBoundary (primeGeometry)
open PrimeRemainderDecaySchedule (last_cutoff_ge_dyadic)
open PrimeRemainderGeometricHinge (crossing lastCutoff primeHinge prime_entry_at_boundary)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The pure geometric weight at the exact horizon has a dyadic tail.
Use the existing cutoff comparison with unit scale and the same
denominator and horizon. -/
theorem geometric_terminal_power (grid : Grid) (horizon : PTm 1) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*r) (scalarAt horizon x)) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    Γ ⊢[PRAAx] le (unit r*pw S H) (pw (succ S) H) := by
  intro S H
  let G : Grid := { grid with scale := one }
  let e : PTm n := pw one (num 3)
  have scale : scalarAt G.scale x = one := by
    simp only [G,scalarAt,PTm.subst_succ,PTm.subst_zero]
  have eh : Γ ⊢[PRAAx] e ≐ one := pw_numeral 1 3
  have enough : Γ ⊢[PRAAx] le (scalarAt G.denominator x*r) (pw (scalarAt G.scale x) (num 3)*scalarAt horizon x) := by
    rw [scale]
    exact le_congr (.eqRefl _) ((congrMul eh (.eqRefl H)).eqTrans (one_mul H)).eqSymm hH
  have cutoff := last_cutoff_ge_dyadic G horizon r x hS enough
  have cut : scalarAt (lastCutoff G horizon) x = quo (pw (pw (succ S) e) H) (pw (pw S e) H) := by
    simp only [G,S,H,e,lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,
      PTm.subst_succ,PTm.subst_zero]
  rw [cut] at cutoff
  have base (B : PTm n) : Γ ⊢[PRAAx] pw (pw B e) H ≐ pw B H :=
    congrAp2 powF (.eqRefl H) ((congrAp2 powF eh (.eqRefl B)).eqTrans (pw_one B))
  have recode : Γ ⊢[PRAAx] quo (pw (pw (succ S) e) H) (pw (pw S e) H) ≐
      quo (pw (succ S) H) (pw S H) := by
    ipra_congr (quo (var 0) (var 1) : PTm 2) with [base (succ S),base S] using [subst_ap2]
  have fit : Γ ⊢[PRAAx] le (unit r) (quo (pw (succ S) H) (pw S H)) :=
    le_congr (.eqRefl _) recode cutoff
  exact le_congr (mul_comm _ _) (.eqRefl _) (le_trans (mul_le_mul_left (pw S H) fit)
    (Division.mul_quo_le (Common.pos_of_one_le (pw_one_le hS H))))

/-- Either original terminal row has size at most the pure geometric
tail. For the negative row, actual entry pays the prime multiplier. -/
theorem terminal_weight_bound (positive : Bool) (grid : Grid) (horizon p : PTm 1) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*r) (scalarAt horizon x))
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let H := scalarAt horizon x
    let g := primeGeometry positive grid horizon p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let Z := scalarAt g.coefficient x*pw B H
    Γ ⊢[PRAAx] bounded (radiusPoint Z (num 9*pw A H)) one (unit r) := by
  intro H g A B Z
  let S := scalarAt grid.denominator x
  let E := pw (scalarAt grid.scale x) (num 3)
  let U := pw (succ S) E
  let V := pw S E
  let D := num 9*pw A H
  have A_read : A = succ S*U := by
    simp only [A,g,S,E,U,primeGeometry,primeHinge,scalarAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,subst_ap2]
  have dRead : Γ ⊢[PRAAx] D ≐ num 9*(pw (succ S) H*pw U H) :=
    congrMul (.eqRefl _) (A_read.symm ▸ pw_mul_bases (succ S) U H)
  have hU : Γ ⊢[PRAAx] le one U := pw_one_le (Common.one_le_succ S) E
  have hA : Γ ⊢[PRAAx] le one A := A_read.symm ▸ positive_product _ _ (Common.one_le_succ S) hU
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le hA H)
  have bound : Γ ⊢[PRAAx] le Z (num 9*pw S H*pw U H) := by
    cases positive
    · have cf : scalarAt g.coefficient x = num 9*scalarAt p x := by
        simp only [g,primeGeometry,Bool.false_eq_true,if_false,scalarAt,PTm.subst_num,PTm.subst_mul]
      have rate : B = S*V := by
        simp only [B,g,primeGeometry,primeHinge,S,E,V,scalarAt,Bool.false_eq_true,if_false,PTm.subst_mul,
          PTm.subst_num,subst_ap2]
      have entry : Γ ⊢[PRAAx] le (scalarAt p x*pw V H) (pw U H) :=
        by simpa only [S,E,U,V,H,primeHinge,scalarAt,PTm.subst_num,PTm.subst_succ,subst_ap2] using
          (prime_entry_at_boundary grid horizon p x active)
      unfold Z
      rw [cf,rate]
      exact le_congr
        ((by ipra_ring : Γ ⊢[PRAAx] num 9*pw S H*(scalarAt p x*pw V H) ≐
          (num 9*scalarAt p x)*(pw S H*pw V H)).eqTrans (congrMul (.eqRefl _) (pw_mul_bases S V H).eqSymm))
        (.eqRefl _) (mul_le_mul_left (num 9*pw S H) entry)
    · have cf : scalarAt g.coefficient x = num 9 := by
        simp only [g,primeGeometry,if_true,scalarAt,PTm.subst_num]
      have rate : B = S*U := by
        simp only [B,g,primeGeometry,primeHinge,S,E,U,scalarAt,if_true,PTm.subst_mul,
          PTm.subst_num,PTm.subst_succ,subst_ap2]
      unfold Z
      rw [cf,rate]
      exact le_congr ((congrMul (.eqRefl _) (pw_mul_bases S U H)).eqTrans (by ipra_ring)).eqSymm
        (.eqRefl _) (le_refl _)
  have pure := geometric_terminal_power (Γ := Γ) grid horizon r x hS hH
  have pay : Γ ⊢[PRAAx] le ((num 9*pw S H*pw U H)*unit r) D :=
    le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (num 9*pw U H)*pw (succ S) H ≐
      num 9*(pw (succ S) H*pw U H)).eqTrans dRead.eqSymm)
      (mul_le_mul_left (num 9*pw U H) pure)
  exact bounded_radius_mono _ _ _ _ _ hD (unit_positive r)
    (le_congr (.eqRefl _) (one_mul D).eqSymm (le_trans (mul_le_mul_right (unit r) bound) pay))
    (radius_bounded Z D hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothTerminal
