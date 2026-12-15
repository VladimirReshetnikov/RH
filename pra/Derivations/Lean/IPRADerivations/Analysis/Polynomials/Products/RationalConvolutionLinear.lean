import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Core.EvalTactics

/-! # Weighted sums in the left factor of a rational convolution

The two indices are a degree in the left polynomial and a member
of the family. Interchanging them lets one use a single weighted
prefactor for a family with a common right polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalConvolutionLinear

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalEulerProduct (jumpValue subst_jumpValue contribution_jump)
open RationalPolynomialProductGaussianEmbedding (coefficient contribution contributionBody
  contribution_body_at contribution_outside product product_lookup subst_product)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalFiniteFubini (row column row_sum_at column_sum_at)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2)

def weightedBody : PTm 2 :=
  let x := sndT (var 1)
  multiply (entry (fstT (var 1)) (var 0)) (entry (inst2 f (var 0) (fstT x)) (sndT x))

def weightedCoefficient (W A T i : PTm n) :=
  sum (weightedBody f) T (pairT W (pairT A i))
ipra_subst weightedCoefficient [subst_sum]

theorem weighted_at (W A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody f) j (pairT W (pairT A i)) ≐
      multiply (entry W j) (entry (inst2 f j A) i) := by
  ipra_eval [weightedBody,subst_entry,subst_inst2,subst_multiply]
  exact multiply_congr (.eqRefl _) (entry_congr
    (congrInst2 f (.eqRefl j) ((snd_pair W (pairT A i)).fstE)) (.eqRefl i))

def cellData (W A B M k : PTm n) := pairT (pairT W A) (pairT B (pairT M k))
ipra_subst cellData

def cell (W A B M k i j : PTm n) :=
  multiply (entry W j) (multiply (entry (inst2 f j A) i) (jumpValue B M i k))
ipra_subst cell [subst_inst2,subst_entry,subst_multiply,subst_jumpValue]

def matrix : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  cell f (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0) (var 1)

theorem cell_at (W A B M k i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f) i j (cellData W A B M k) ≐ cell f W A B M k i j := by
  ipra_eval [matrix,cellData,subst_cell]

theorem row_at (W A B M k i T : PTm n) :
    Γ ⊢[PRAAx] row (matrix f) i T (cellData W A B M k) ≐
      multiply (weightedCoefficient f W A T i) (jumpValue B M i k) := by
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_cellData,subst_jumpValue]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((cell_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  exact (multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_congr (.eqRefl _) (weighted_at _ _ _ _ _).eqSymm))

theorem column_at (W A B M k j N : PTm n) :
    Γ ⊢[PRAAx] column (matrix f) j N (cellData W A B M k) ≐
      multiply (entry W j) (coefficient (inst2 f j A) B M N k) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_cellData,subst_data,subst_inst2,subst_entry]
  rw [← column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((cell_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm
  exact multiply_congr (.eqRefl _) ((contribution_body_at _ _ _ _ _).eqTrans
    (contribution_jump _ _ _ _ _)).eqSymm

def products : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  product (inst2 f (var 0) (fstT x)) (sndT x) (fstT y) (sndT y)

def productData (A B N M : PTm n) := pairT (pairT A B) (pairT N M)
ipra_subst productData

theorem product_left_congr (B N M : PTm n) {P Q : PTm n} (h : Γ ⊢[PRAAx] P ≐ Q) :
    Γ ⊢[PRAAx] product P B N M ≐ product Q B N M := by
  ipra_rw [h] using [subst_product]

theorem products_at (A B N M j : PTm n) :
    Γ ⊢[PRAAx] inst2 (products f) j (productData A B N M) ≐ product (inst2 f j A) B N M := by
  ipra_eval [products,productData,subst_product,subst_inst2]
  exact product_left_congr _ _ _ (congrInst2 f (.eqRefl j) (fst_pair (pairT A B) (pairT N M)).fstE)

/-- Equality through degree k suffices, including when the sum is empty. -/
theorem product_weighted (W A T P B N M k : PTm n) (hk : Γ ⊢[PRAAx] le k (N+M))
    (h : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift k) ⟶
      entry (Syn.shift P) (var 0) ≐ weightedCoefficient f (Syn.shift W) (Syn.shift A)
        (Syn.shift T) (var 0))) :
    Γ ⊢[PRAAx] entry (product P B N M) k ≐
      weightedCoefficient (products f) W (productData A B N M) T k := by
  refine (product_lookup _ _ _ _ _ hk).eqTrans ?_
  refine Prf.eqTrans ?_ ((RationalFiniteFubini.fubini (matrix f) (succ N) T
    (cellData W A B M k)).eqTrans ?_)
  · refine RationalKernel.sum_eq _ _ _ _ _ ?_
    ipra_enter [_hi] using [subst_data,subst_pairT,subst_cellData]
    ipra_scope i sh Δ shifting [k]
    refine (contribution_body_at _ _ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ ((row_sum_at _ _ _ _).eqTrans (row_at _ _ _ _ _ _ _ _)).eqSymm
    ipra_cases (lt_or_le k' i) as [late,early]
    · refine (contribution_outside _ _ _ _ _ late).eqTrans ?_
      exact ((multiply_congr (.eqRefl _) (RationalEulerProduct.jump_back _ _ _ _ late)).eqTrans
        (RationalDivision.multiply_zero_right _)).eqSymm
    exact (contribution_jump _ _ _ _ _).eqTrans (multiply_congr (h.allOpen.wk.wk.impE early) (.eqRefl _))
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hk] using [subst_pairT,subst_productData,subst_cellData]
  refine (column_sum_at _ _ _ _).eqTrans ((column_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (weighted_at _ _ _ _ _).eqSymm
  exact multiply_congr (.eqRefl _) ((product_lookup _ _ _ _ _ hk).eqSymm.eqTrans
    (entry_congr (products_at _ _ _ _ _ _).eqSymm (.eqRefl _)))

#print axioms product_left_congr
#print axioms products_at
#print axioms product_weighted
#print axioms weighted_at
#print axioms cell_at
#print axioms row_at
#print axioms column_at

end LeanProofs.IPRA.Analysis.RationalConvolutionLinear
