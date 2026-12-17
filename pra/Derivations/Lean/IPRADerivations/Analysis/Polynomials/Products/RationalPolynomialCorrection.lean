import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPolynomialMonicCompanionGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Products.RationalGraphSums

/-! # Local bounds for corrections of polynomial matrices

A correction only needs a bound where the two tables differ.
Once a right change is integral, a bound on the changed original
table and a bound on the untransformed correction suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open RationalAlgebra (add_congr)
open RationalBlockTriangular (matAdd_at)
open RationalDivision (subtract add_subtract_cancel_left subtract_self
  subtract_rationalEq_congr rationalEq_refl rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans)
open RationalIntegralColumns (weightedTail)
open RationalMatrixAlgebra (matEq matEqRow integralRect)
open RationalPolynomialMonicCompanionGaussianEmbedding (difference difference_lookup)
open RationalWeightedLocal (coefficients get)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q A C B h k r d i j u : PTm n}

private def correctionBody : PTm 3 :=
  let data := fstT (var 2)
  difference (cell (fstT data) (var 0) (var 1)) (cell (sndT data) (var 0) (var 1))
    (succ (sndT (var 2)))

def correction (C A h k d : PTm n) :=
  table correctionBody h k (pairT (pairT C A) d)

ipra_subst correction

theorem correction_at (C A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) (hu : Γ ⊢[PRAAx] lt u (succ d)) :
    Γ ⊢[PRAAx] entry (cell (correction C A h k d) i j) u ≐
      subtract (entry (cell C i j) u) (entry (cell A i j) u) := by
  have e : Γ ⊢[PRAAx] cell (correction C A h k d) i j ≐
      difference (cell C i j) (cell A i j) (succ d) := by
    refine (table_lookup correctionBody h k (pairT (pairT C A) d) i j hi hj).eqTrans ?_
    ipra_eval [correctionBody]
  exact (entry_congr e (.eqRefl _)).eqTrans (difference_lookup _ _ _ _ hu)

theorem correction_sum (C A h k d : PTm n) :
    Γ ⊢[PRAAx] sliceSum C A (correction C A h k d) h k d := by
  unfold sliceSum matEq matEqRow
  ipra_enter [hu,hi,hj]
  let sh (x : PTm n) := Syn.shift (Syn.shift (Syn.shift x))
  have e := (slice_at _ _ hi hj).eqTrans (correction_at (sh C) (sh A) hi hj hu)
  have a := (matAdd_at _ _ _ _ _ _ hi hj).eqTrans ((add_congr (slice_at (sh A) (var 2) hi hj) e).eqTrans
    (add_subtract_cancel_left _ _))
  exact rationalEq_trans (rationalEq_of_eq (slice_at _ _ hi hj))
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq a) (rationalEq_recode _)))

theorem correction_weight (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k)
    (hc : Γ ⊢[PRAAx] coefficients p q (cell C i j) (succ d))
    (ha : Γ ⊢[PRAAx] coefficients p q (cell A i j) (succ d)) :
    Γ ⊢[PRAAx] coefficients p q (cell (correction C A h k d) i j) (succ d) := by
  unfold coefficients
  ipra_enter [hu] with [hp,hi,hj,hc,ha] using [AnalyticNumberTheory.Fermat.subst_prime,
    RationalWeightedLocal.subst_coefficients,RationalWeightedLocal.subst_weighted]
  exact RationalWeightedLocal.congr _ (.eqRefl _) (correction_at _ _ hi hj hu)
    (RationalWeightedLocal.sum _ _ _ _ hp (get _ _ _ _ _ hc hu)
      (RationalWeightedLocal.negate _ _ _ hp (get _ _ _ _ _ ha hu)))

theorem correction_absent (q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k)
    (eq : Γ ⊢[PRAAx] .all (value (Syn.shift (cell C i j)) (Syn.shift d) (var 0) ≐
      value (Syn.shift (cell A i j)) (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] coefficients p q (cell (correction C A h k d) i j) (succ d) := by
  unfold coefficients
  ipra_enter [hu] with [hp,hi,hj,eq] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_value,RationalMatrixAlgebra.subst_up_shift,RationalWeightedLocal.subst_weighted]
  refine RationalWeightedLocal.congr _ (.eqRefl _) ((correction_at _ _ hi hj hu).eqTrans ?_)
    (RationalWeightedLocal.empty _ _ hp)
  refine (subtract_rationalEq_congr (coefficient_of_values _ _ _ _ hu ?_) (rationalEq_refl _)).eqTrans
    (subtract_self _)
  simpa only [Syn.shift,Syn.subst_subst,Syn.subst_var,Syn.up_succ,GaussianPolynomialDeterminantTerms.subst_cell]
    using eq

theorem weighted_correction (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] integralRect p B k r)
    (src : Γ ⊢[PRAAx] weightedTail p q (changeTable A B h k r d) h zero r d)
    (delta : Γ ⊢[PRAAx] weightedTail p q (correction C A h k d) h zero k d) :
    Γ ⊢[PRAAx] weightedTail p q (changeTable C B h k r d) h zero r d :=
  weighted_sum hp (change_sum _ _ (correction_sum _ _ _ _ _)) src (weighted_change_right hp delta hb)

#print axioms correction_sum
#print axioms correction_weight
#print axioms correction_absent
#print axioms weighted_correction

end LeanProofs.IPRA.Analysis.RationalGraphColumns
