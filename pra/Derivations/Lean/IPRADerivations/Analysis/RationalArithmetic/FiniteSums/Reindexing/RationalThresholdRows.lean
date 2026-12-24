import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalCommonDenominator
import IPRADerivations.Core.Fubini

/-! # Counting by size thresholds in a rational sum

Row t includes the whole weight a(i) when u(i) ≤ t+1.
Its common denominator is (t+1)(t+2). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.ReciprocalThreshold

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalFubini (row_entry rowBody)
open RationalFiniteFubini (row)
open RationalFiniteSum (sum_common)
open RationalNonnegativePowers (fraction_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hits (a u : PTm 2) : PTm 3 :=
  inst2 a (var 1) (var 2) * eqb (monus (inst2 u (var 1) (var 2)) (var 0)) zero

def count (a u : PTm 2) (K z v : PTm n) := inst2 (oB (hits a u)) v (pairT K z)

ipra_subst count [subst_inst2]

theorem count_sum (a u : PTm 2) (K z v : PTm n) :
    Γ ⊢[PRAAx] count a u K z v ≐ ap2 (sumF (rowB (hits a u))) K (pairT v z) :=
  oB_at _ _ _ _

theorem hit_at (a u : PTm 2) (v i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (hits a u)) i (pairT v z) ≐
      inst2 a i z * eqb (monus (inst2 u i z) v) zero := by
  refine (Fubini.row_pt _ _ _ _).eqTrans ?_
  ipra_eval! [hits,subst_inst2,subst_eqb]

def table (a u : PTm 2) : PTm 3 :=
  fraction (inst2 a (var 1) (var 2) *
    eqb (monus (inst2 u (var 1) (var 2)) (succ (var 0))) zero)
    (succ (var 0) * succ (succ (var 0)))

theorem entry (a u : PTm 2) (t i z : PTm n) :
    Γ ⊢[PRAAx] inst3 (table a u) t i z ≐
      fraction (inst2 a i z * eqb (monus (inst2 u i z) (succ t)) zero) (succ t * succ (succ t)) := by
  ipra_eval! [table,subst_fraction,subst_inst2,subst_eqb]

theorem row_count {M : PRAModel} {x : M.V} (a u : PTm 2) (K z t : PTm 1) :
    (row (table a u) t K z ≐ fraction (count a u K z (succ t)) (succ t * succ (succ t))) ∈ theory M x := by
  have pos : le one (succ t * succ (succ t)) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)
  have eq := sum_common (F := rowBody (table a u)) (k := K) (y := pairT t z)
    (A := rowB (hits a u)) (z := pairT (succ t) z) pos (by
      intro i _
      ipra_derive []
      exact (row_entry _ _ _ _).eqTrans ((entry a u t i z).eqTrans
        (fraction_congr (hit_at _ _ _ _ _).eqSymm (.eqRefl _))))
  ipra_derive [eq]
  exact eq.eqTrans (fraction_congr (count_sum _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms count_sum
#print axioms hit_at
#print axioms entry
#print axioms row_count

end LeanProofs.IPRA.Analysis.ReciprocalThreshold
