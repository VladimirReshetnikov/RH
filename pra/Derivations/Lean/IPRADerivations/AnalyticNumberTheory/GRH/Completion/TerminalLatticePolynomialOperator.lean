import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialAction

/-! Take the charged operator to be the actual polynomial in the
local generator. Both the commutator and the numerator comparison
then vanish identically, regardless of denominator losses. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at rightMap_id_left_at same_refl)
open TerminalLatticeKrylov (orbit orbit_zero orbit_succ subst_orbit)
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matScale matScale_at subst_matScale
  matAdd_congr matScale_congr rightMap_add_left rightMap_add_right rightMap_scale_left rightMap_scale_right)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalLatticeKrylov (reversed subst_reversed back_at column_at only_zero)
open TerminalLatticeKrylov (agrees commutes certificate relation matchesTrace exact_near
  evaluate existsLocal provide charge)
open TerminalLatticeApprox (factor)
open TerminalIndexedDenominator (digits)
open SpreadCodedMatrixAlgebra (matScale_mul)
open RationalGaussianEmbedding (embed subst_embed)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (U H r m : PTm n) := polynomial U (matrix H m one) r m
def charged (c U H r m : PTm n) := matScale (embed c) (value U H r m) r r
ipra_subst value
ipra_subst charged

theorem value_central (U H r m : PTm n) : Γ ⊢[PRAAx] central U (value U H r m) r :=
  polynomial_central _ _ _ _

theorem commutator (p v c U H r m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] commutes p v U (charged c U H r m) r :=
  exact_near hp (scale_central _ (value_central _ _ _ _))

theorem on_vector (U H b r m : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (value U H r m) b r r one) (evaluate U b H r m) r one :=
  polynomial_on _ _ _ _ _

theorem numerator (p d v c U H b r m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agrees p d v U (charged c U H r m) b c H r m := by
  apply exact_near hp
  apply SpreadMatrixTrace.flip
  have e := chain (rightMap_scale_left (embed c) (value U H r m) b r r one)
    (matScale_congr (.eqRefl (embed c)) (on_vector (Γ := Γ) U H b r m))
  exact chain (matScale_congr (.eqRefl (factor p d)) e) (matScale_mul _ _ _ _ _)

theorem build (p v T c F H m U a b r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r)
    (hz : Γ ⊢[PRAAx] matIntegral p (charged c U H r m) r r)
    (ha : Γ ⊢[PRAAx] matIntegral p a one r) (hb : Γ ⊢[PRAAx] matIntegral p b r one)
    (ht : Γ ⊢[PRAAx] matchesTrace p (succ v) U a b r T m)
    (he : Γ ⊢[PRAAx] relation p (digits p (charge c F H m) m + v) F U b r m) :
    Γ ⊢[PRAAx] existsLocal p v T c F H m :=
  provide _ _ _ _ _ _ _ U (charged c U H r m) a b r
    (.andI hu (.andI hz (.andI ha (.andI hb (.andI ht
      (.andI (commutator _ _ _ _ _ _ _ hp) (.andI he (numerator _ _ _ _ _ _ _ _ _ hp))))))))

#print axioms value_central
#print axioms commutator
#print axioms on_vector
#print axioms numerator
#print axioms build

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
