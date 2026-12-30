import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumUnmovedSeries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor

/-! # The conductor and discriminant of the ordinary vacuum

The quadratic norm 2310 contains each prime of the conductor.
One copy for each of the a+1 binary and b+1 ternary factors,
and one more for 5·7·11, give a uniform lifting exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumOrdinary

open_ipra

open LeanProofs.IPRA.Analysis.GaussianSignedShell (invertible)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root lift)
open TerminalVacuumUnmovedSeries (series args reciprocal)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt)
open SpreadNeighborOrdinaryConductor (conductor odd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conductor_positive (a b : PTm n) : Γ ⊢[PRAAx] le one (conductor a b) := by
  have ho : Γ ⊢[PRAAx] le one (odd : PTm n) := by
    unfold odd
    exact le_of_eq_add (d := num 384) (by ipra_ring)
  exact Common.one_le_mul _ _ (pw_one_le (num_le (a := 1) (b := 2) (by decide)) (succ a))
    (Common.one_le_mul _ _ (pw_one_le (num_le (a := 1) (b := 3) (by decide)) (succ b)) ho)

theorem conductor_dvd (a b : PTm n) :
    Γ ⊢[PRAAx] dvd (conductor a b) (pw (num 2310) (a+b+num 3)) := by
  have d₂ : Γ ⊢[PRAAx] dvd (num 2 : PTm n) (num 2310) :=
    dvd_of_multiple (k := num 1155) (by ipra_ring)
  have d₃ : Γ ⊢[PRAAx] dvd (num 3 : PTm n) (num 2310) :=
    dvd_of_multiple (k := num 770) (by ipra_ring)
  have d₀ : Γ ⊢[PRAAx] dvd (odd : PTm n) (num 2310) := by
    unfold odd
    exact dvd_of_multiple (k := num 6) (by ipra_ring)
  have e : Γ ⊢[PRAAx] a+b+num 3 ≐ succ a + succ (succ b) := by ipra_ring
  have split := (congrAp2 powF e (.eqRefl (num 2310))).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (.eqRefl _) (pw_succ _ _)))
  exact dvd_congr split.eqSymm (dvd_mul_pair (Common.pw_dvd_of_dvd (succ a) d₂)
    (dvd_mul_pair (Common.pw_dvd_of_dvd (succ b) d₃) d₀))

theorem disc_mod_eight : Γ ⊢[PRAAx] rem (num 9239 : PTm n) (num 8) ≐ num 7 := by
  have eq : Γ ⊢[PRAAx] (num 9239 : PTm n) ≐ num 7 + num 8 * num 1154 := by ipra_ring
  exact (rem_of_eq eq).eqTrans ((Division.rem_add_mul _ _ _).eqTrans
    (Euler.rem_small (num_le (a := 2) (b := 8) (by decide))
      (num_lt (a := 7) (b := 8) (by decide))))

theorem discriminant : Γ ⊢[PRAAx]
    Primes.prime (num 9239 : PTm n) ⋏ (rem (num 9239) (num 8) ≐ num 7) :=
  .andI SpreadNeighborSplitChart.disc_prime disc_mod_eight

theorem root_at (a b : PTm n) :
    let k := a+b+num 3
    let r := root (num 2310) k
    let P := conductor a b
    Γ ⊢[PRAAx] (rem (r*r+num 2310) P ≐ rem r P) ⋏ dvd P (pw r k) :=
  lift _ _ _ (conductor_dvd a b)

theorem reciprocal_closed (E Q : PTm 3) :
    let L : PTm 4 := var 0
    let a : PTm 4 := var 1
    let b : PTm 4 := var 2
    let e : PTm 4 := var 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (invertible (series E Q) (args L (conductor a b) (num 9239) e)) :=
  closeUniv 4 (reciprocal E Q _ _ _ _ (conductor_positive _ _) discriminant.andE₁ discriminant.andE₂)

#print axioms root_at
#print axioms reciprocal_closed
#print axioms conductor_positive
#print axioms conductor_dvd
#print axioms disc_mod_eight
#print axioms discriminant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumOrdinary
