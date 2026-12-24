import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitWeightedEntries
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalLinearCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearIdentities

/-! # Vanishing of the Newton sum for any kernel column

Combine the equations at s and N−s to remove the two correction
terms. The resulting uncorrected sum vanishes at units, hence at
every index by the gcd induction. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open RationalAlgebra (multiply_congr add_congr)
open RationalArithmetic (add multiply)
open RationalDivision (multiply_eq_zero_right multiply_zero_right rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (integerCode subst_integerCode)
open RationalSignedInteger (natCode subst_natCode)
open RationalKernelColumn (column)
open NewtonWeightedKernel (data subst_data kernel summand summand_at supported supported_at subst_supported)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x e X K i j s : PTm n}

private theorem reflected_term (e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (supp : Γ ⊢[PRAAx] supported f N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] add (inst2 (corrected f) i (pairT s (data N e x)))
      (multiply (integerCode (sign (succ e))) (inst2 (corrected f) i (pairT (monus N s) (data N e x)))) ≐
      multiply (natCode two) (inst2 (summand f) i (pairT s (data N e x))) := by
  refine (add_congr (corrected_at f N e s x i) (multiply_congr (.eqRefl _)
    (corrected_at f N e (monus N s) x i))).eqTrans
      (Prf.eqTrans ?_ (multiply_congr (.eqRefl _) (summand_at f N e s x i)).eqSymm)
  ipra_cases eq_or_ne (gcd i N) one as [ui,off] with [hn,hs,us,supp,hi]
  · exact weighted_reflected_sum e _ hn hs us ui
  · have z := rationalEq_of_eq (supported_at supp hi off)
    have drop (a b : PTm n) := (multiply_congr (.eqRefl a) (multiply_eq_zero_right (a := b) z)).eqTrans
      (multiply_zero_right _)
    exact (add_congr (multiply_eq_zero_right z) (drop _ _)).eqTrans
      ((RationalSumZero.add_zero_right _ RationalMatrixAlgebra.wellFormed_scalarZero).eqTrans
        (drop _ _).eqSymm)

theorem reflected_rows (e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (supp : Γ ⊢[PRAAx] supported f N x) :
    Γ ⊢[PRAAx] add (rowSum f N e s x) (multiply (integerCode (sign (succ e)))
      (rowSum f N e (monus N s) x)) ≐ multiply (natCode two) (kernel f N e s x) := by
  refine RationalSumLinearity.sum_add_mul_eq_mul (corrected f) (corrected f) (summand f)
    N _ _ _ _ _ ?_
  ipra_enter [hi] with [hn,hs,us,supp] using [subst_data,subst_pairT,subst_supported,
    subst_sign,subst_integerCode,subst_natCode,↓Gcd.subst_gcd]
  exact reflected_term (Syn.shift e) hn hs us supp hi

theorem unit_vanish (h : Γ ⊢[PRAAx] annihilates N e X K) (hj : Γ ⊢[PRAAx] lt j K)
    (hn : Γ ⊢[PRAAx] le two N) (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] kernel column N e s (pairT X j) ≐ scalarZero := by
  have u := UnitReflection.reflected hn hs us
  exact RationalLinearCancellation.zero_of_sum_eq_double
    (reflected_rows e hn hs us (column_supported h hj)) (row_zero h hj hs us)
    (row_zero h hj u.andE₁ u.andE₂) (RationalFiniteSum.sum_well_formed _ _ _)

theorem all_vanish (t : PTm n) (h : Γ ⊢[PRAAx] annihilates N e X K)
    (hj : Γ ⊢[PRAAx] lt j K) (hn : Γ ⊢[PRAAx] le two N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] kernel column N e t (pairT X j) ≐ scalarZero := by
  refine NewtonWeightedKernel.vanish t (le_trans Common.one_le_two hn) he (column_supported h hj) ?_
  ipra_enter [hs,us] with [h,hj,hn] using [subst_annihilates,subst_pairT,↓Gcd.subst_gcd]
  exact unit_vanish h hj hn hs us

#print axioms reflected_rows
#print axioms unit_vanish
#print axioms all_vanish

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
