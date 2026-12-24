import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonKernelCriterion
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalizedRotation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueCorrelation

/-! # Normalized residue tests for the unit matrix

Multiplying the rational row by the positive common denominator
gives the negative of the corresponding integer kernel. Thus the
bounded kernel tests apply directly to the normalized Newton vector. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_right)
open RationalFiniteSum (sum_well_formed)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIntegerNormalization (integerCode integerCode_congr subst_integerCode)
open RationalSignedInteger (natCode subst_natCode code_mul)
open RationalNaturalFractions (cancel_natCode)
open RationalSumLinearity (sum_homogeneous scaled_term)
open GaussianRationalFubini (rowBody)
open RationalResidueCorrelation (applyRow grid params applyRow_at subst_params)
open NewtonWeightedKernel (kernel summand summand_at data subst_data)
open NewtonUnitMatrix (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m t x : PTm n} {f : PTm 2}

private theorem clear_entry (m i j : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (entry (vector N m) (rem (i*j) N)) ≐
      multiply (integerCode (-ZT.ofNat one)) (NewtonUnitDistribution.value N m i j) := by
  have hr := (div_mod_at (x := i*j) (Common.pos_of_one_le hn)).andE₂
  refine ipra_chain [multiply_congr (.eqRefl _) (vector_at m hr), clear m _ hn,
    integerCode_congr ?_, ← code_mul (-ZT.ofNat one) (beta N (succ m) (rem (i*j) N))]
  ipra_lc

theorem clear_row (f : PTm 2) (m t x : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (applyRow f N (vector N m) t x) ≐
      multiply (integerCode (-ZT.ofNat one)) (kernel f N m t x) := by
  refine ipra_chain [
    ← sum_homogeneous (rowBody (grid f)) N (natCode (denominator N m))
      (pairT t (params N (vector N m) x)), ?_,
    sum_homogeneous (summand f) N (integerCode (-ZT.ofNat one)) (pairT t (data N m x))]
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_bind j _hj with [hn] shifting [N,m,t,x] using [subst_pairT,subst_natCode,
    subst_denominator,subst_params,subst_vector,subst_integerCode,ZT.subst_neg,ZT.subst_ofNat,subst_data]
  exact ipra_chain [
    scaled_term (rowBody (grid f)) j (natCode (denominator N' m'))
      (pairT t' (params N' (vector N' m') x')),
    multiply_congr (.eqRefl _) (applyRow_at f N' (vector N' m') t' x' j),
    ← multiply_associative _ _ _,multiply_congr (clear_entry m' t' j hn) (.eqRefl _),
    multiply_associative _ _ _,
    ← multiply_congr (.eqRefl _) (summand_at f N' m' t' x' j),
    ← scaled_term (summand f) j (integerCode (-ZT.ofNat one)) (pairT t' (data N' m' x'))]

theorem row_zero (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] kernel f N m t x ≐ scalarZero) :
    Γ ⊢[PRAAx] applyRow f N (vector N m) t x ≐ scalarZero := by
  refine cancel_natCode (denominator_pos m hn) (sum_well_formed _ _ _)
    RationalMatrixAlgebra.wellFormed_scalarZero ?_
  exact ipra_chain [clear_row f m t x hn,multiply_congr (.eqRefl _) h,
    multiply_zero_right _,← multiply_zero_right _]

theorem test_rows (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] tests f N m x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      applyRow f (Syn.shift N) (Syn.shift (vector N m)) (var 0) (Syn.shift x) ≐ scalarZero) := by
  ipra_enter [hi] with [hn] using [subst_vector]
  exact row_zero hn (h.andE₂.allOpen.wk.impE hi).andE₂.andE₁

#print axioms clear_row
#print axioms row_zero
#print axioms test_rows

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
