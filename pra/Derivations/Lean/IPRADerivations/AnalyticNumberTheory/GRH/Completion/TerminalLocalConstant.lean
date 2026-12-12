import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDiagonal
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantNorm
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-! A scalar ratio in the original monic quotient. Its coefficient
table has a single possible nonzero cell in the constant position,
and its norm has the expected signed valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConstant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianMonicCyclicBasis (basis)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at values values_lookup)
open GaussianRationalFiberVandermonde (table table_lookup table_row_length)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalar_det_congr)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open Primes (prime)
open RationalArithmetic (select_one select_zero)
open RationalGaussianEmbedding (embed embed_eq_iff embed_congr embed_canonical embed_zero scalarZero)
open RationalMonicConstantNorm (constantValues scalar_det_at_constant)
open RationalMonicScalarNorm (norm norm_embedding embedded_matrix_matches_polynomial)
open RationalPrimeValuation (ratio value nonzero value_ratio value_power congr_value)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarPowerGaussianEmbedding (power power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 := TerminalLocalDiagonal.entry (fstT (var 2)) (var 0+one) (sndT (var 2))
def constant (x m : PTm n) := table body m one (pairT x m)
ipra_subst constant

theorem shape (x m : PTm n) : Γ ⊢[PRAAx] rowShape (constant x m) m zero := by
  unfold rowShape
  ipra_enter [hi]
  exact table_row_length _ _ _ _ _ hi

theorem lookup (x m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (constant x m) i zero ≐ TerminalLocalDiagonal.entry x (i+one) m := by
  refine (table_lookup body m one (pairT x m) i zero hi (le_refl one)).eqTrans ?_
  ipra_congr (TerminalLocalDiagonal.entry (var 0) (var 1+one) (var 2) : PTm 3)
    with [fst_pair x m,.eqRefl i,snd_pair x m] using [inst3,body,TerminalLocalDiagonal.subst_entry]

theorem basis_entry (x m i : PTm n) :
    Γ ⊢[PRAAx] embed (TerminalLocalDiagonal.entry x (i+one) m) ≐
      qmul (basis m zero i) (embed x) := by
  ipra_by_cases e : i+one ≐ m
  · have bit := eqb_of_eq e
    exact (embed_congr (select_one _ _ _ bit)).eqTrans
      ((qmul_one_right _ (embed_canonical x)).eqSymm.eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_congr (select_one _ _ _ bit).eqSymm (.eqRefl _))))
  · have bit := eqb_of_ne e
    exact (embed_congr (select_zero _ _ _ bit)).eqTrans (embed_zero.eqTrans
      ((qmul_zero_left _).eqSymm.eqTrans (qmul_congr (select_zero _ _ _ bit).eqSymm (.eqRefl _))))

theorem read (x m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (values (matrix (constant x m) m one) m (embed scalarZero)) i ≐
      qmul (basis m zero i) (embed x) := by
  let M := matrix (constant x m) m one
  have len := row_shape_at _ _ _ i (RationalBivariateGaussianEmbedding.embedded_row_shape (constant x m) m zero) hi
  have first := (matrix_lookup (constant x m) m one i zero hi (le_refl one)).eqTrans
    (embed_congr (lookup x m i hi))
  exact (values_lookup M m (embed scalarZero) i hi).eqTrans
    ((singleton_evaluation _ _ len).eqSymm.eqTrans
      ((recode_congr first).eqTrans ((recode_eq _ (embed_canonical _)).eqTrans (basis_entry x m i))))

theorem evaluation (x m : PTm n) :
    Γ ⊢[PRAAx] constantValues (matrix (constant x m) m one) m (embed scalarZero) (embed x) := by
  unfold constantValues
  ipra_enter [hi]
  exact read _ _ _ hi

theorem scalar (F m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (norm F (constant x m) m) (power x m) := by
  let G := constant x m
  have agreement := embedded_matrix_matches_polynomial F G m (.andI hm (.andI hF (shape x m)))
  have left := (norm_embedding F G m).eqTrans (scalar_det_congr _ _ _ agreement)
  have form := scalar_det_at_constant (matrix F m one) (matrix G m one) m (embed scalarZero) (embed x) hm
    (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape G m zero) (evaluation x m)
  exact (embed_eq_iff _ _).iffMp (left.eqTrans (form.eqTrans (power_embedding x m).eqSymm))

theorem valuation (p F m a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    let y := norm F (constant (ratio p a b) m) m
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y) (ZT.ofNat m*⟨a,b⟩) := by
  intro y
  have base := value_ratio p a b hp
  have pow := value_power p (ratio p a b) m hp base.andE₁
  have result := congr_value p y _ hp pow.andE₁ (scalar F m _ hm hF)
  refine .andI result.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq result.andE₂,ZT.toZ_eq pow.andE₂,ZT.toZ_mul,ZT.toZ_eq base.andE₂,ZT.toZ_mul]

#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalConstant
