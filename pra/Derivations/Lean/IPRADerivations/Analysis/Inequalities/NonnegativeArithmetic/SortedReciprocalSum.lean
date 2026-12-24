import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.SortedThresholdCount
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalThresholdSum

/-! # Reciprocal prefixes from complete threshold counts

Only the last term uses the prefix length. All smaller thresholds
can be counted in the full list, even if the prefix ends inside a tie. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction)
open RationalAlgebra (add_congr)
open RationalArithmetic (add)
open RationalFiniteSum (sum)
open RationalNonnegativePowers (fraction_congr)
open ReciprocalThreshold (layer)

theorem sorted.decompose {M : PRAModel} {x : M.V} {K k : PTm 1} {u : PTm 2}
    (h : sorted M x u K) (a : PTm 2) (cut : lt k K ∈ theory M x)
    (size : ∀ i, lt i K ∈ theory M x → le one (inst2 u i (var 0)) ∈ theory M x) :
    let z := (var 0 : PTm 1)
    let v := inst2 u k z
    (sum (fraction a u) (succ k) z ≐ add (sum (layer a u) (pred v) (pairT K z))
      (fraction (ap2 (sumF a) (succ k) z) v)) ∈ theory M x := by
  intro z v
  have eq : (v ≐ succ (pred v)) ∈ theory M x := ipra_fact [pos := size k cut] => Common.pos_of_one_le pos
  have parts := ReciprocalThreshold.decompose (M := M) (x := x) (u := u)
    (k := succ k) (K := K) (m := pred v) (z := z) a (by
      intro i hi
      have ik := ipra_fact [hi] => Order.le_of_lt_succ hi
      refine ⟨size i (ipra_fact [ik,cut] => lt_of_le_of_lt ik cut),?_⟩
      ipra_derive [eq,small := h.mono ik cut]
      exact le_congr (.eqRefl _) eq small) (by
        intro t ht
        apply h.count_prefix a cut
        ipra_derive [eq,ht]
        exact lt_congr (.eqRefl _) eq.eqSymm (Order.lt_succ_of_le ht))
  ipra_derive [eq,parts]
  exact parts.eqTrans (add_congr (.eqRefl _) (fraction_congr (.eqRefl _) eq.eqSymm))

#print axioms sorted.decompose

end LeanProofs.IPRA.Analysis.BinaryDamping
