import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensorAdjugate

/-! A prime avoiding both factor determinants avoids the signed determinant of the tensor product. This uses only the two integral adjugates and the determinant of their scalar product. -/

set_option autoImplicit false
set_option maxHeartbeats 234000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadNeighborKronecker (kron subst_kron read_pair outer inner)
open SpreadMatrixTrace (same subst_same read)

variable {a b t : PTm n}

open SpreadNeighborAdjugate (adjugate integral_adjugate)
open SpreadNeighborKronecker (integers)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalNaturalScale (naturalPoint)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborDeterminantDivisor (scalar_divisor scalar_balance scalar_product_det prime_to_power)
open SpreadNeighborCoefficientCount (natural_signed)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul eq_one_of_coprime_dvd)

variable {A B s u D p : PTm n}

theorem avoid_product (hp : Γ ⊢[PRAAx] Primes.prime p)
    (x : Γ ⊢[PRAAx] neg (rem s p ≐ zero)) (y : Γ ⊢[PRAAx] neg (rem u p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (s*u) p ≐ zero) := by
  have h := prime_eq_succ_pred hp
  have g := coprime_mul h (gcd_prime hp x) (gcd_prime hp y)
  refine .impI ?_
  have e : (rem (s*u) p ≐ zero) :: Γ ⊢[PRAAx] p ≐ one :=
    eq_one_of_coprime_dvd h.wk g.wk Prf.hyp0
  exact lt_irrefl one _ (le_congr (.eqRefl _) e hp.andE₁.wk)

theorem tensor_balance (hb : Γ ⊢[PRAAx] le one b)
    (ia : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral A a) (ib : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral B b)
    (ha : Γ ⊢[PRAAx] scalarDet A a ≐ signed s zero) (hc : Γ ⊢[PRAAx] scalarDet B b ≐ signed u zero)
    (hd : Γ ⊢[PRAAx] scalarDet (kron A B a b a b) (b*a) ≐ signed D zero) :
    let w := scalarDet (left A B a b) (b*a)
    Γ ⊢[PRAAx] qmul (signed D zero) (signed (SpreadNeighborScalar.plus w) (SpreadNeighborScalar.minus w)) ≐
      signed (pw (s*u) (b*a)) zero := by
  intro w
  have h := integers hb (integral_adjugate ia) (integral_adjugate ib)
  have e := (recode_eq _ (scalar_det_canonical _ _)).eqSymm.eqTrans
    (SpreadNeighborIntegralDeterminant.determinant h)
  have f := tensor_scalar hb (ha.eqTrans (natural_signed _).eqSymm) (hc.eqTrans (natural_signed _).eqSymm)
  exact (qmul_congr hd.eqSymm e.eqSymm).eqTrans ((qmul_commutative _ _).eqTrans
    ((scalar_det_multiply _ _ _).eqSymm.eqTrans (scalar_product_det f)))

theorem tensor_unit (hb : Γ ⊢[PRAAx] le one b)
    (ia : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral A a) (ib : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral B b)
    (ha : Γ ⊢[PRAAx] scalarDet A a ≐ signed s zero) (hc : Γ ⊢[PRAAx] scalarDet B b ≐ signed u zero)
    (hd : Γ ⊢[PRAAx] scalarDet (kron A B a b a b) (b*a) ≐ signed D zero)
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (x : Γ ⊢[PRAAx] neg (rem s p ≐ zero)) (y : Γ ⊢[PRAAx] neg (rem u p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem D p ≐ zero) := by
  have e := tensor_balance hb ia ib ha hc hd
  have h := prime_eq_succ_pred hp
  have z := dvd_congr_left h.eqSymm (dvd_zero (pred p))
  refine .impI ((prime_to_power hp (avoid_product hp x y) (b*a)).wk.impE ?_)
  exact scalar_divisor h.wk e.wk (dvd_congr (monus_zero D).eqSymm Prf.hyp0)
    (dvd_congr (zero_monus D).eqSymm z.wk)

theorem tensor_positive (hb : Γ ⊢[PRAAx] le one b)
    (ia : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral A a) (ib : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral B b)
    (ha : Γ ⊢[PRAAx] scalarDet A a ≐ signed s zero) (hc : Γ ⊢[PRAAx] scalarDet B b ≐ signed u zero)
    (hd : Γ ⊢[PRAAx] scalarDet (kron A B a b a b) (b*a) ≐ signed D zero)
    (x : Γ ⊢[PRAAx] le one s) (y : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le one D := by
  have e := scalar_balance (tensor_balance hb ia ib ha hc hd)
  have z := pw_one_le (Common.one_le_mul _ _ x y) (b*a)
  ipra_rcases zero_or_succ D as h | h with [e,z]
  · ipra_rw [h] at e
    ipra_rw* [zero_mul,add_zero] at e
    exact .botE _ (lt_irrefl zero _ (le_congr (.eqRefl _) e z))
  exact Common.one_le_of_pos h

#print axioms tensor_positive
#print axioms tensor_balance
#print axioms tensor_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
