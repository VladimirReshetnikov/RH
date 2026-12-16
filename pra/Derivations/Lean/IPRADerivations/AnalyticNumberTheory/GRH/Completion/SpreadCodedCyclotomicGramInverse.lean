import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianCyclotomicInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedKroneckerDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryConductor
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Discriminant coprimality for the ordinary and tower conductors -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner (qzero qadd qmul canonical canonical_congr
  subst_qzero subst_qadd subst_qmul qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical qadd_congr qmul_congr
  qmul_zero_left qmul_zero_right qzero_add subst_qone)
open GaussianRationalMetric (qnegative qnegative_canonical subst_qnegative)
open GaussianRationalConjugation (point point_congr point_zero point_one subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_zero_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul subst_naturalPoint)
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_congr_parts
  signed_zero signed_one signed_add signed_neg signed_canonical subst_signed)
open GaussianRationalFiberVandermonde (table table_lookup subst_table delta subst_delta
  delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at deltaBody deltaSum
  delta_body_at sum_delta_canonical matrixProduct product_lookup subst_scalarData
  subst_matrixProduct)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual subst_scalarDet
  scalar_cell_at subst_scalarCellsEqual subst_scalarRowEqual)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_lookup subst_diagonal weight_upper)
open GaussianRationalValueEquality (valueEqual value_equal_of_code value_equal_refl
  value_equal_trans subst_valueEqual)
open SpreadOrthogonalProjector (adjoint gram adjoint_at subst_adjoint subst_gram)
open TerminalRowWeightedGram (weightedGram)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard conductor tower_conductor
  tower_totient degree_totient power_product)
open SpreadCodedKroneckerDeterminant (scalarCellsEqual_refl isIntCell integerRow integerCells
  isIntCell_congr isIntCell_signed isIntCell_qzero isIntCell_qone isIntCell_qnegative
  isIntCell_qadd isIntCell_qmul isIntCell_natural integerCells_at detPos detNeg detDisc
  kron isKron kron_isKron kron_read isKron_at integerCells_of_isKron
  scalarCellsEqual_of_isKron matrixProduct_of_isKron gram_kron matrixProduct_kron_diagonal
  block_kron_discriminant_coprime subst_isIntCell subst_integerRow subst_integerCells
  subst_kron subst_isKron subst_detPos subst_detNeg)

open private one_le_pw from
  IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianCyclotomicInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem general_conductor_discriminant_coprime (P E : PTm 2) (L x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hBases : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ le two (inst2 P (var 0) (Syn.shift x))))
    (hCop : Γ ⊢[PRAAx] neg (rem (num 9239 * iterModulus P E L x) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc
      (kron block (iterForm P E L x) two two (iterWidth P E L x) (iterWidth P E L x))
      (two * iterWidth P E L x)) p ≐ zero) := by
  have hSpec := iter_spec P E L x hBases
  have hPosQ : Γ ⊢[PRAAx] le one (iterModulus P E L x) := hSpec.andE₂.andE₁
  have hIntC : Γ ⊢[PRAAx] integerCells (iterForm P E L x) (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₁
  have hIntG : Γ ⊢[PRAAx] integerCells (iterInv P E L x) (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₁
  have hGramG : Γ ⊢[PRAAx] scalarCellsEqual (iterInv P E L x)
      (gram (iterInvFrame P E L x) (iterModulus P E L x) (iterWidth P E L x))
      (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₂.andE₁
  have hProdCG : Γ ⊢[PRAAx] scalarCellsEqual
      (matrixProduct (iterForm P E L x) (iterInv P E L x) (iterWidth P E L x))
      (diagonal (naturalPoint (iterModulus P E L x)) (iterWidth P E L x) (iterWidth P E L x))
      (iterWidth P E L x) :=
    hSpec.andE₂.andE₂.andE₂.andE₂.andE₂
  exact block_kron_discriminant_coprime hp hPosQ
    (kron_isKron block (iterForm P E L x) two two (iterWidth P E L x) (iterWidth P E L x))
    hIntC hIntG hGramG hProdCG hCop

/-! ## Section 5: Ordinary Conductor & Tower Conductor Discriminant Coprimality -/

def ordinaryCycForm (α β : PTm 1) (x : PTm n) : PTm n :=
  iterForm bases (exponents α β) (num 5) x

def ordinaryLattice (α β : PTm 1) (x : PTm n) : PTm n :=
  kron block (ordinaryCycForm α β x) two two
    (iterWidth bases (exponents α β) (num 5) x) (iterWidth bases (exponents α β) (num 5) x)

def towerAlpha : PTm 1 := succ (succ (succ (fstT (var 0))))
def towerBeta : PTm 1 := succ (sndT (var 0))

def towerLattice (s e : PTm n) : PTm n :=
  ordinaryLattice towerAlpha towerBeta (pairT s e)

private theorem detDisc_congr {K m1 m2 : PTm n} (h : Γ ⊢[PRAAx] m1 ≐ m2) :
    Γ ⊢[PRAAx] detDisc K m1 ≐ detDisc K m2 := by
  ipra_congr (detDisc (var 0) (var 1) : PTm 2) with [.eqRefl K, h]
    using [detDisc, subst_detPos, subst_detNeg, PTm.subst_monus]

open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (rem_congr_left prime_not_dvd_mul not_dvd_of_lt)

theorem ordinary_conductor_discriminant_coprime (α β : PTm 1) (x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h9239 : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero))
    (hq : Γ ⊢[PRAAx] neg (rem (conductor (inst1 α x) (inst1 β x)) p ≐ zero)) :
    Γ ⊢[PRAAx] neg (rem (detDisc (ordinaryLattice α β x)
      (two * phi (conductor (inst1 α x) (inst1 β x)))) p ≐ zero) := by
  have hWidth : Γ ⊢[PRAAx] iterWidth bases (exponents α β) (num 5) x ≐
      phi (conductor (inst1 α x) (inst1 β x)) := degree_totient α β x
  have hMod : Γ ⊢[PRAAx] iterModulus bases (exponents α β) (num 5) x ≐
      conductor (inst1 α x) (inst1 β x) := power_product α β x
  have hModNz : Γ ⊢[PRAAx] neg (rem (iterModulus bases (exponents α β) (num 5) x) p ≐ zero) := by
    refine .impI (.impE hq.wk ?_)
    exact (rem_congr_left hMod.wk.eqSymm).eqTrans Prf.hyp0
  have hProdNz := prime_not_dvd_mul hp h9239 hModNz
  have hRaw := general_conductor_discriminant_coprime bases (exponents α β) (num 5) x p hp
    (bases_guard (num 5) x) hProdNz
  have hDetEq : Γ ⊢[PRAAx] detDisc (ordinaryLattice α β x)
        (two * iterWidth bases (exponents α β) (num 5) x) ≐
      detDisc (ordinaryLattice α β x) (two * phi (conductor (inst1 α x) (inst1 β x))) :=
    detDisc_congr (congrMul (.eqRefl two) hWidth)
  refine .impI (.impE hRaw.wk ?_)
  exact (rem_congr_left hDetEq.wk).eqTrans Prf.hyp0

theorem ordinary_tower_discriminant_coprime_of_room (s e p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p) :
    Γ ⊢[PRAAx] neg (rem (detDisc (towerLattice s e)
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) p ≐ zero) := by
  let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
  let x0 := pairT s e
  have hAlpha : Γ ⊢[PRAAx] inst1 towerAlpha x0 ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have hBeta : Γ ⊢[PRAAx] inst1 towerBeta x0 ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have hCond : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x0) (inst1 towerBeta x0) ≐ q := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [hAlpha, hBeta]
      using [SpreadNeighborOrdinaryConductor.subst_conductor]
  have hPhi : Γ ⊢[PRAAx] phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) ≐ phi q := by
    ipra_congr (phi (var 0) : PTm 1) with [hCond] using [phi]
  have he1 : Γ ⊢[PRAAx] le one (pw (num 3) e) := one_le_pw (by ipra_le!) e
  have hs1 : Γ ⊢[PRAAx] le one (pw two s) := one_le_pw (by ipra_le!) s
  have hProdPos : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e * pw two s) := by
    have ha : Γ ⊢[PRAAx] le (num 3) (num 3 * pw (num 3) e) :=
      le_congr (Common.mul_one_right (num 3)) (.eqRefl _) (mul_le_mul_left (num 3) he1)
    have hb : Γ ⊢[PRAAx] le (num 3 * pw (num 3) e) (num 3 * pw (num 3) e * pw two s) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hs1)
    exact le_trans ha hb
  have hPhiLow : Γ ⊢[PRAAx] le (num 11520) (phi q) := by
    have hMul : Γ ⊢[PRAAx] le (num 3840 * num 3) (num 3840 * (num 3 * pw (num 3) e * pw two s)) :=
      mul_le_mul_left (num 3840) hProdPos
    refine le_congr (by ipra_ring : Γ ⊢[PRAAx] num 11520 ≐ num 3840 * num 3).eqSymm
      (tower_totient s e).eqSymm hMul
  have hPFloor : Γ ⊢[PRAAx] le (num 46081) p := by
    have hStep1 : Γ ⊢[PRAAx] le (succ (num 4 * num 11520)) (succ (num 4 * phi q)) :=
      Order.succ_le_succ (mul_le_mul_left (num 4) hPhiLow)
    exact le_trans (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 46081 ≐ succ (num 4 * num 11520)).eqSymm
      (.eqRefl _) hStep1) hRoom
  have h9239 : Γ ⊢[PRAAx] neg (rem (num 9239) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h18480 : Γ ⊢[PRAAx] neg (rem (num 18480) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h3 : Γ ⊢[PRAAx] neg (rem (num 3) p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (Foundations.NumeralPrimes.num_lt (by norm_num)) hPFloor)
  have h2 : Γ ⊢[PRAAx] neg (rem two p ≐ zero) :=
    not_dvd_of_lt (by ipra_le!) (lt_of_lt_of_le (by ipra_le! : Γ ⊢[PRAAx] lt two (num 46081)) hPFloor)
  have hPow3 := SpreadNeighborDeterminantDivisor.prime_to_power hp h3 e
  have hPow2 := SpreadNeighborDeterminantDivisor.prime_to_power hp h2 s
  have hQNz : Γ ⊢[PRAAx] neg (rem q p ≐ zero) :=
    prime_not_dvd_mul hp h18480 (prime_not_dvd_mul hp (prime_not_dvd_mul hp h3 hPow3) hPow2)
  have hCondNz : Γ ⊢[PRAAx] neg (rem (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0)) p ≐ zero) := by
    refine .impI (.impE hQNz.wk ?_)
    exact (rem_congr_left hCond.wk.eqSymm).eqTrans Prf.hyp0
  have hCop := ordinary_conductor_discriminant_coprime towerAlpha towerBeta x0 p hp h9239 hCondNz
  have hDetEq : Γ ⊢[PRAAx] detDisc (towerLattice s e)
        (two * phi (conductor (inst1 towerAlpha x0) (inst1 towerBeta x0))) ≐
      detDisc (towerLattice s e) (two * phi q) :=
    detDisc_congr (congrMul (.eqRefl two) hPhi)
  refine .impI (.impE hCop.wk ?_)
  exact (rem_congr_left hDetEq.wk).eqTrans Prf.hyp0

#print axioms general_conductor_discriminant_coprime
#print axioms ordinary_conductor_discriminant_coprime
#print axioms ordinary_tower_discriminant_coprime_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedCyclotomicGramInverse
