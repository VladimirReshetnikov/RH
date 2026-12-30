import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianDiagonalRotation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianMinorPolynomial

/-! # Factoring the common power out of a rotated determinant

The equality is polynomial in z, so it also holds at zero. The
extracted power depends only on the column count and the shift. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMinorProjection

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open PrimeRemainderLocalPolynomialFold (valueBody)
open TerminalRowCauchyBinet (groupedBody grouped_body_kept grouped_body_skipped rectangular_cauchy_binet)
open TerminalRowIncreasing (increasing_rows_bit_cases increasing_word_bit_reflection)
open TerminalRowMultiplicity (digitRows)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMatrixFiniteSums (sum_scale_of)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarRectangularDeterminant (orderedData rectangularProduct)
open GaussianScalarDeterminant (scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b N s : PTm n}

private theorem arrange (w v a c : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (qmul w v) a) c ≐ qmul w (qmul (qmul a c) v) :=
  (qmul_associative _ _ _).eqTrans ((qmul_associative _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)))

theorem rotated_word (A B δ z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] lt s (pw b N)) :
    Γ ⊢[PRAAx] inst2 groupedBody s (orderedData (rotate A b N δ z) B b N) ≐
      qmul (power z (initialWeight δ N)) (inst2 valueBody s (pairT (rows A B b N) z)) := by
  ipra_cases increasing_rows_bit_cases (digitRows b N s) N as [off,on] with [hb,hs]
  · exact (grouped_body_skipped _ _ _ _ _ off).eqTrans
      ((qmul_congr (.eqRefl _) (skipped A B z hs off)).eqTrans (qmul_zero_right _)).eqSymm
  have inc := (increasing_word_bit_reflection b N s).iffMp on
  exact (grouped_body_kept _ _ _ _ _ on).eqTrans
    ((qmul_congr (selected_rotation A δ z hb inc) (.eqRefl _)).eqTrans
      ((arrange _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (kept A B z hb hs on).eqSymm)))

/-- Cauchy–Binet with the minimum rotation weight removed from every increasing selection. -/
theorem determinant_rotation (A B N δ z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (rectangularProduct (rotate A b N δ z) B b N) N ≐
      qmul (power z (initialWeight δ N)) (evaluate (polynomial A B b N) z) := by
  refine (rectangular_cauchy_binet _ _ _ _ hb).eqTrans ((sum_scale_of ?_).eqTrans
    (qmul_congr (.eqRefl _) (polynomial_evaluation A B b N z).eqSymm))
  ipra_enter [hs] with [hb]
  exact rotated_word _ _ _ _ hb hs

#print axioms rotated_word
#print axioms determinant_rotation

end LeanProofs.IPRA.Analysis.GaussianMinorProjection
