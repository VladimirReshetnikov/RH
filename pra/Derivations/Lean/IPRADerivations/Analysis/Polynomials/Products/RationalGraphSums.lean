import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.Polynomials.Products.RationalCompressedWeights
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGraph

/-! # Sums of directly bounded columns and measured columns

A constant right change distributes over sums of coefficient slices.
For a graph basis one summand can be controlled directly and the
other through weighted maps from the measured coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq integralRect_matAdd)
open RationalDivision (rationalEq_refl rationalEq_of_eq)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalMatrixDistributivity (matMul_add_left scaleMat_add)
open RationalLocalInversion (integral_scale_at wellFormedRect_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalScalarRows (compressedTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q A B X Y E W L h k r l d u F m : PTm n}

/-- On the first k columns, A is the sum of X and Y. -/
def sliceSum (A X Y h k d : PTm n) := Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶
  matEq (slice (Syn.shift A) (Syn.shift h) (Syn.shift k) (var 0))
    (matAdd (slice (Syn.shift X) (Syn.shift h) (Syn.shift k) (var 0))
      (slice (Syn.shift Y) (Syn.shift h) (Syn.shift k) (var 0)) (Syn.shift h) (Syn.shift k))
    (Syn.shift h) (Syn.shift k))

ipra_subst sliceSum [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matAdd,subst_slice]

theorem sliceSum_at (eq : Γ ⊢[PRAAx] sliceSum A X Y h k d)
    (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] matEq (slice A h k u) (matAdd (slice X h k u) (slice Y h k u) h k) h k := by
  ipra_elim eq at u with [hu] using [sliceSum,subst_matEq,subst_matAdd,subst_slice]

theorem slice_change (A B h k r : PTm n) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] matEq (slice (changeTable A B h k r d) h r u)
      (matMul (slice A h k u) B h k r) h r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hu]
  exact rationalEq_of_eq ((slice_at _ _ hi hj).eqTrans (changeTable_at _ _ _ hi hj hu))

theorem change_sum (B r : PTm n) (eq : Γ ⊢[PRAAx] sliceSum A X Y h k d) :
    Γ ⊢[PRAAx] sliceSum (changeTable A B h k r d) (changeTable X B h k r d)
      (changeTable Y B h k r d) h r d := by
  unfold sliceSum
  ipra_enter [hu] with [eq] using [subst_sliceSum,subst_matAdd,subst_matEq]
  refine matEq_trans (slice_change _ _ _ _ _ hu) ?_
  refine matEq_trans (matMul_congr_left _ _ _ _ (sliceSum_at eq hu)) ?_
  exact matEq_trans (matMul_add_left _ _ _ _ _ _)
    (matAdd_congr_matEq (matEq_symm (slice_change _ _ _ _ _ hu)) (matEq_symm (slice_change _ _ _ _ _ hu)))

theorem weighted_sum (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] sliceSum A X Y h k d)
    (hx : Γ ⊢[PRAAx] weightedTail p q X h zero k d)
    (hy : Γ ⊢[PRAAx] weightedTail p q Y h zero k d) :
    Γ ⊢[PRAAx] weightedTail p q A h zero k d := by
  unfold weightedTail weightedRow RationalWeightedLocal.coefficients
  ipra_enter [hi,hj,_low,hu] with [hp,eq,hx,hy] using [subst_prime,subst_sliceSum,
    subst_weightedTail,RationalWeightedLocal.subst_weighted,subst_entry,subst_cell]
  have both := integralRect_matAdd _ _ _ _ _ hp (weighted_slice hx hu) (weighted_slice hy hu)
  have e := scaleMat_congr_matEq (rationalEq_refl (Syn.shift (Syn.shift (Syn.shift q)))) (sliceSum_at eq hu)
  have bound := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans e (scaleMat_add _ _ _ _ _)) both
  exact RationalWeightedLocal.congr _ (.eqRefl _) (slice_at _ _ hi hj).eqSymm (integral_scale_at bound hi hj)

theorem graph_sum (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] sliceSum A X Y h k d)
    (direct : Γ ⊢[PRAAx] weightedTail p q X h zero k d)
    (maps : Γ ⊢[PRAAx] sliceMaps p q Y E W h L k d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable A (S W L k) h k k d) h zero k d :=
  weighted_sum hp (change_sum _ _ eq) (weighted_graph W L hp direct) (graph_of_maps hp maps)

theorem compressed_graph_sum (e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le m (succ e))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p F m)
    (hk : Γ ⊢[PRAAx] le k l)
    (eq : Γ ⊢[PRAAx] sliceSum A X Y h k d)
    (direct : Γ ⊢[PRAAx] weightedTail p q X h zero k d)
    (maps : Γ ⊢[PRAAx] sliceMaps p q Y E W h L k d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable (compressedTable F m A h l d e) (S W L k) h k k e)
      h zero k e :=
  weighted_compressed_change e hp hm hd hf hk (graph_sum hp eq direct maps)

#print axioms change_sum
#print axioms weighted_sum
#print axioms graph_sum
#print axioms compressed_graph_sum

end LeanProofs.IPRA.Analysis.RationalGraphColumns
