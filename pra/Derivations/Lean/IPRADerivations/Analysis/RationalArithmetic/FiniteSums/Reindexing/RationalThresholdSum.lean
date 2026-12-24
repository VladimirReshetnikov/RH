import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdColumns

/-! # Finite partial summation by size thresholds

For sizes 1 ≤ u(i) ≤ m+1, sum the weights up to each threshold
v = 1,...,m with coefficient 1/(v(v+1)). The endpoint term is
the total weight divided by m+1, including entries of size m+1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ReciprocalThreshold

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalFiniteFubini (rowSumBody row_sum_at columnSumBody)
open RationalFiniteSum (sum term sum_eq_on sum_add_on sum_common)

def layer (a u : PTm 2) : PTm 2 :=
  fraction (inst2 (oB (hits a u)) (succ (var 0)) (var 1)) (succ (var 0) * succ (succ (var 0)))

theorem layer_at {n : ℕ} (a u : PTm 2) (K z t : PTm n) :
    term (layer a u) t (pairT K z) =
      fraction (count a u K z (succ t)) (succ t * succ (succ t)) := by
  rw [term,inst2]
  simp only [layer,subst_fraction,subst_inst2,PTm.subst_succ,PTm.subst_mul,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,count]

variable {M : PRAModel} {x : M.V} {u : PTm 2} {K k m z : PTm 1}

theorem decompose (a : PTm 2)
    (size : ∀ i, lt i k ∈ theory M x →
      le one (inst2 u i z) ∈ theory M x ∧ le (inst2 u i z) (succ m) ∈ theory M x)
    (agree : ∀ t, lt t m ∈ theory M x →
      (count a u k z (succ t) ≐ count a u K z (succ t)) ∈ theory M x) :
    (sum (fraction a u) k z ≐ add (sum (layer a u) m (pairT K z))
      (fraction (ap2 (sumF a) k z) (succ m))) ∈ theory M x := by
  have cols := sum_add_on (M := M) (x := x) (k := k) (F := fraction a u)
    (G := columnSumBody (table a u)) (A := share a) (y := z) (z := pairT m z) (w := pairT (succ m) z)
    (fun i hi => column_value a (size i hi).1 (size i hi).2)
  have endpt := sum_common (M := M) (x := x) (k := k) (F := share a) (y := pairT (succ m) z)
    (A := a) (z := z) (d := succ m) (by ipra_derive []; exact Common.one_le_succ _)
    (by intro i _; ipra_derive []; exact share_at a i _ _)
  have rows := sum_eq_on (M := M) (x := x) (k := m)
    (F := rowSumBody (table a u)) (y := pairT k z) (G := layer a u) (z := pairT K z) (by
      intro t ht
      rw [layer_at]
      ipra_derive [row := row_count (M := M) (x := x) a u k z t,same := agree t ht]
      exact (row_sum_at _ _ _ _).eqTrans (row.eqTrans
        (RationalNonnegativePowers.fraction_congr same (.eqRefl _))))
  ipra_derive [cols,rows,endpt]
  exact cols.eqTrans (add_congr ((RationalFiniteFubini.fubini (table a u) m k z).eqSymm.eqTrans rows) endpt)

#print axioms layer_at
#print axioms decompose

end LeanProofs.IPRA.Analysis.ReciprocalThreshold
