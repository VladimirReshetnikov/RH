import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskNormLogLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskProductLogFold
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareMixedTail
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-! Sum the original norm-log linearization with one reciprocal-square
budget and one common dyadic observation allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormLogLinearFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianReciprocalSquareMixedTail (rowsBounded rowNumerator rowDenominator mixed_tail_bound)
open CountedDiskMercatorLogCell (realTwice subst_realTwice)
open CountedDiskProductLogFold (logBody logSum log_at)
open CountedDiskNormLogLinear (linear_of_near_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nearRows (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (let i := var 0
        let z := inst2 f i (Syn.shift x)
        lt i (Syn.shift N) ⟶ canonical z ⋏ distanceBounded z qone (num 3) (num 4) ⋏
          distanceBounded z qone (num 3) (succ (succ i)))

def linearBody (f : PTm 2) : PTm 2 := realTwice (qsub f qone)

def linearSum (f : PTm 2) (N x : PTm n) : PTm n := sum (linearBody f) N x

theorem linear_at (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (linearBody f) i x ≐ realTwice (qsub (inst2 f i x) qone) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (realTwice (qsub f qone)) ≐ realTwice (qsub (inst2 f i x) qone)
  rw [subst_realTwice, subst_qsub, GaussianRationalReciprocal.subst_qone]
  exact .eqRefl _

private def quadraticCost : PTm n := num 8208*num 3*num 3

ipra_subst quadraticCost

private theorem linear_rows (f : PTm 2) (p N x : PTm n) (near : Γ ⊢[PRAAx] nearRows f N x) :
    Γ ⊢[PRAAx] rowsBounded (differenceBody (logBody f) (linearBody f)) one N quadraticCost one (num 31) (unit p)
      (pairT (pairT p x) x) := by
  unfold rowsBounded
  ipra_enter [hi] using [subst_pairT, subst_quadraticCost]
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  let z := inst2 f i (sh x)
  let k := succ (succ i)
  have localRow : Δ ⊢[PRAAx] canonical z ⋏ distanceBounded z qone (num 3) (num 4) ⋏
      distanceBounded z qone (num 3) k :=
    near.allOpen.wk.impE hi
  have error := linear_of_near_unit (sh p) z (num 3) k
    (Common.one_le_succ _) localRow.andE₁ localRow.andE₂.andE₁ localRow.andE₂.andE₂
  have read := (difference_body_at (Γ := Δ) (logBody f) (linearBody f) i (pairT (sh p) (sh x)) (sh x)).eqTrans
    (qsub_congr (log_at f i (sh p) (sh x)) (linear_at f i (sh x)))
  have ek : Δ ⊢[PRAAx] k ≐ succ (one+i) := by dsimp only [k]; ipra_ring
  have den : Δ ⊢[PRAAx] (k*k)*unit (sh p) ≐ rowDenominator one (unit (sh p)) (succ (one+i)) :=
    congrMul ((one_mul _).eqSymm.eqTrans (congrMul (.eqRefl one) (congrMul ek ek))) (.eqRefl _)
  have nume : Δ ⊢[PRAAx] quadraticCost*unit (sh p)+num 31*(k*k) ≐
      rowNumerator quadraticCost one (num 31) (unit (sh p)) (succ (one+i)) :=
    congrAdd (.eqRefl _) (congrMul (.eqRefl _) ((one_mul _).eqSymm.eqTrans
      (congrMul (.eqRefl one) (congrMul ek ek))))
  exact bound_congr read.eqSymm nume den error

/-- The reciprocal-square part remains bounded independently of the
cutoff. Only the dyadic observation error accumulates over the rows. -/
theorem sum_linear (f : PTm 2) (p N x : PTm n) (near : Γ ⊢[PRAAx] nearRows f N x) :
    Γ ⊢[PRAAx] distanceBounded (logSum f N p x) (linearSum f N x)
      (num 8208*num 3*num 3*unit p+num 31*N) (unit p) := by
  have h := mixed_tail_bound (differenceBody (logBody f) (linearBody f)) one N quadraticCost one
    (num 31) (unit p) (pairT (pairT p x) x) (le_refl one) (le_refl one) (unit_positive p)
    (linear_rows f p N x near)
  exact bound_congr (finite_sum_difference (logBody f) (linearBody f) N (pairT p x) x)
    (by unfold quadraticCost; ipra_ring) (by ipra_ring) h

#print axioms sum_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormLogLinearFold
