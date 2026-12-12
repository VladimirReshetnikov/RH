import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceIntegralCertificate
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! A scalar diagonal matrix in the native rational matrix encoding.
Its determinant has valuation m times the signed exponent of the
prime ratio placed on the diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDiagonal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarTriangularDeterminant (belowZeros belowRow upper_triangular_det diagonalBody diagonal_body_at)
open Primes (prime)
open RationalArithmetic (select select_zero select_one)
open RationalGaussianEmbedding (embed embed_congr embed_eq_iff scalarZero embed_zero)
open RationalPrimeValuation (ratio value nonzero value_ratio value_power congr_value)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (x i j : PTm n) := select (eqb i j) scalarZero x
def body : PTm 3 := entry (var 2) (var 0) (var 1)
def diagonal (x m : PTm n) := table body m m x
ipra_subst entry
ipra_subst diagonal

theorem lookup (x m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (matrix (diagonal x m) m m) i j ≐ embed (entry x i j) := by
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans (embed_congr ?_)
  simpa only [diagonal,body,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using table_lookup body m m x i j hi hj

private theorem triangular (x m : PTm n) :
    Γ ⊢[PRAAx] belowZeros (matrix (diagonal x m) m m) m := by
  unfold belowZeros belowRow
  ipra_enter [hi,hj,hji]
  ipra_scope [i,j] sh Δ shifting [x,m]
  have ne : Δ ⊢[PRAAx] neg (i ≐ j) := .impI ((Common.ne_of_lt hji).wk.impE Prf.hyp0.eqSymm)
  have entryZero := (lookup x' m' i j hi hj).eqTrans
    ((embed_congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans embed_zero)
  have hz := (GaussianTranslatedNonconstant.recode_congr entryZero).eqTrans
    GaussianRationalMonicReconstruction.recode_zero
  exact hz

private theorem constant_product (A m z : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      cell (Syn.shift A) (var 0) (var 0) ≐ Syn.shift z)) :
    Γ ⊢[PRAAx] qprod diagonalBody m A ≐ power z m := by
  ipra_induct_upto m
  · exact (product_zero diagonalBody A).eqTrans (power_zero z).eqSymm
  · ipra_step [ih,hi]
    refine (product_succ _ _ _).eqTrans (Prf.eqTrans (qmul_congr ih ?_) (power_succ _ _).eqSymm)
    rw [diagonal_body_at]
    exact h.allOpen.wk.wk.impE hi

theorem determinant_power (x m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (diagonal x m) m)
      (RationalScalarPowerGaussianEmbedding.power x m) := by
  apply (embed_eq_iff _ _).iffMp
  refine (determinant_embedding _ _).eqTrans ((upper_triangular_det _ _ (triangular x m)).eqTrans
    ((constant_product _ m (embed x) ?_).eqTrans (RationalScalarPowerGaussianEmbedding.power_embedding x m).eqSymm))
  ipra_enter [hi]
  ipra_scope i sh Δ shifting [x,m]
  have row := (lookup x' m' i i hi hi).eqTrans (embed_congr
    (select_one _ _ _ (eqb_of_eq (.eqRefl i))))
  exact row

theorem valuation (p m a b : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let d := determinant (diagonal (ratio p a b) m) m
    Γ ⊢[PRAAx] nonzero d ⋏ ZT.eq (value p d) (ZT.ofNat m*⟨a,b⟩) := by
  intro d
  have base := value_ratio p a b hp
  have pow := value_power p (ratio p a b) m hp base.andE₁
  have result := congr_value p d _ hp pow.andE₁ (determinant_power _ _)
  refine .andI result.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq result.andE₂,ZT.toZ_eq pow.andE₂,ZT.toZ_mul,ZT.toZ_eq base.andE₂,ZT.toZ_mul]

#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDiagonal
