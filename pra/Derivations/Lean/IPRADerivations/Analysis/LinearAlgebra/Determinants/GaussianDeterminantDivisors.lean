import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalMultiples
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedProducts
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient

/-! A product with a scalar table bounds the primes of a determinant.
For coded tables R and B with integer determinants, the determinant
of R divides the determinant of the product R B. If R B is N times
the identity on the square of size m, the determinant of the product
is N^m, so a prime that does not divide N does not divide the
determinant of R. The row tests ask that a split prime be prime to
the measured discriminant of a reference table; by this criterion it
suffices to exhibit a table B with integer determinant and R B = N.
The weaker identity R B R = N R suffices when the determinant of R is
at least one. The determinant of R is taken in the form signed D zero. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantDivisor

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianNaturalMultiples (signed_natural)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_det)
open GaussianRationalReciprocal (power)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open SourceCoefficientReductionSignedScalar (signed signed_mul signed_congr_parts)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_sub' eq_one_of_coprime_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianSignedProducts (signed_parts signed_balance scalar_balance scalar_divisor)

variable {R B m D K c e p a b : PTm n}

/-- With integer determinants `D` of `R`, `c − e` of `B` and `K` of the product: `K = D (c − e)`. -/
theorem product_balance (dR : Γ ⊢[PRAAx] scalarDet R m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (dP : Γ ⊢[PRAAx] scalarDet (matrixProduct R B m) m ≐ signed K zero) :
    Γ ⊢[PRAAx] K + D*e ≐ D*c := by
  have E : Γ ⊢[PRAAx] signed K zero ≐ signed (D*c) (D*e) :=
    dP.eqSymm.eqTrans ((scalar_det_multiply R B m).eqTrans ((qmul_congr dR dB).eqTrans
      ((signed_mul D zero c e).eqTrans (signed_congr_parts (by ipra_ring) (by ipra_ring)))))
  exact (signed_balance E).eqTrans (add_zero _)

/-- A divisor of the determinant of a factor divides the determinant of the product. -/
theorem divisor (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (dR : Γ ⊢[PRAAx] scalarDet R m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (dP : Γ ⊢[PRAAx] scalarDet (matrixProduct R B m) m ≐ signed K zero)
    (h : Γ ⊢[PRAAx] dvd p D) : Γ ⊢[PRAAx] dvd p K :=
  dvd_sub' hp (dvd_congr (product_balance dR dB dP).eqSymm (dvd_mul' hp c h)) (dvd_mul' hp e h)

/-- A number prime to the determinant of the product is prime to the determinant of the factor. -/
theorem prime_to_factor (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (dR : Γ ⊢[PRAAx] scalarDet R m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (dP : Γ ⊢[PRAAx] scalarDet (matrixProduct R B m) m ≐ signed K zero)
    (h : Γ ⊢[PRAAx] neg (rem K p ≐ zero)) : Γ ⊢[PRAAx] neg (rem D p ≐ zero) :=
  .impI (.impE h.wk (divisor hp.wk dR.wk dB.wk dP.wk Prf.hyp0))

/-! ### A product equal to a scalar table -/

variable {N : PTm n}

/-- The power of a natural point is the natural point of the power. -/
theorem natural_power (N m : PTm n) :
    Γ ⊢[PRAAx] power (naturalPoint N) m ≐ naturalPoint (pw N m) :=
  GaussianConstantProduct.natural_power N m

/-- If `R B` is `N` times the identity on the square of size `m`, its determinant is `N^m`. -/
theorem scalar_product_det
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m) :
    Γ ⊢[PRAAx] scalarDet (matrixProduct R B m) m ≐ signed (pw N m) zero :=
  (scalar_det_congr _ _ m h).eqTrans ((diagonal_det (naturalPoint N) m m (le_refl m)).eqTrans
    ((natural_power N m).eqTrans (signed_natural _).eqSymm))

/-- A prime that does not divide `N` divides no power of `N`. -/
theorem prime_to_power (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) (m : PTm n) :
    Γ ⊢[PRAAx] neg (rem (pw N m) p ≐ zero) := by
  have two_le : Γ ⊢[PRAAx] le two p := by
    have h := hp
    unfold prime at h
    exact Prf.andE₁ h
  have hq := prime_eq_succ_pred hp
  refine .impI ?_
  have pe : (rem (pw N m) p ≐ zero) :: Γ ⊢[PRAAx] p ≐ one :=
    eq_one_of_coprime_dvd hq.wk (coprime_pow hq.wk (gcd_prime hp.wk hN.wk) m) Prf.hyp0
  exact lt_irrefl one _ (le_congr (.eqRefl _) pe two_le.wk)

/-- If `R B = N` times the identity with integral determinants of `R` and `B`,
a prime not dividing `N` does not divide the determinant of `R`. -/
theorem prime_to_scalar (hp : Γ ⊢[PRAAx] prime p)
    (dR : Γ ⊢[PRAAx] scalarDet R m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m)
    (hN : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) : Γ ⊢[PRAAx] neg (rem D p ≐ zero) :=
  prime_to_factor (prime_eq_succ_pred hp) dR dB (scalar_product_det h) (prime_to_power hp hN m)

/-! ### A product that reproduces the factor up to a scalar

The identity `C B C = N C` asks less than `C B = N`. It still bounds the primes of the
determinant of `C` when that determinant is at least one. -/

/-- If `C B C = N C` on the square of size `m` and `det C = D ≥ 1`, then `D (c − e) = N^m`. -/
theorem weak_inverse_balance {C : PTm n} (hD : Γ ⊢[PRAAx] le one D)
    (dC : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (matrixProduct C B m) C m)
      (matrixProduct (diagonal (naturalPoint N) m m) C m) m) :
    Γ ⊢[PRAAx] D*c ≐ pw N m + D*e := by
  have left : Γ ⊢[PRAAx] scalarDet (matrixProduct (matrixProduct C B m) C m) m ≐
      signed ((D*c + zero*e)*D + (D*e + zero*c)*zero) ((D*c + zero*e)*zero + (D*e + zero*c)*D) :=
    (scalar_det_multiply _ C m).eqTrans ((qmul_congr ((scalar_det_multiply C B m).eqTrans
      ((qmul_congr dC dB).eqTrans (signed_mul D zero c e))) dC).eqTrans (signed_mul _ _ D zero))
  have scalar : Γ ⊢[PRAAx] scalarDet (diagonal (naturalPoint N) m m) m ≐ signed (pw N m) zero :=
    (diagonal_det (naturalPoint N) m m (le_refl m)).eqTrans
      ((natural_power N m).eqTrans (signed_natural _).eqSymm)
  have right : Γ ⊢[PRAAx] scalarDet (matrixProduct (diagonal (naturalPoint N) m m) C m) m ≐
      signed (pw N m*D + zero*zero) (pw N m*zero + zero*D) :=
    (scalar_det_multiply _ C m).eqTrans ((qmul_congr scalar dC).eqTrans (signed_mul _ zero D zero))
  have b := signed_balance (left.eqSymm.eqTrans ((scalar_det_congr _ _ m h).eqTrans right))
  have t : Γ ⊢[PRAAx] D*(D*c) ≐ D*(pw N m + D*e) := by
    ipra_lc natEq b
  exact Common.mul_cancel_eq (Common.pos_of_one_le hD) t

/-- If `C B C = N C` with integer determinants and `det C ≥ 1`, a prime not dividing `N`
does not divide the determinant of `C`. -/
theorem prime_to_weak_inverse {C : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D)
    (dC : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero)
    (dB : Γ ⊢[PRAAx] scalarDet B m ≐ signed c e)
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct (matrixProduct C B m) C m)
      (matrixProduct (diagonal (naturalPoint N) m m) C m) m)
    (hN : Γ ⊢[PRAAx] neg (rem N p ≐ zero)) : Γ ⊢[PRAAx] neg (rem D p ≐ zero) := by
  have hq := prime_eq_succ_pred hp
  have b := weak_inverse_balance hD dC dB h
  refine .impI (.impE (prime_to_power hp hN m).wk ?_)
  exact dvd_sub' hq.wk (dvd_congr b.wk (dvd_mul' hq.wk c Prf.hyp0)) (dvd_mul' hq.wk e Prf.hyp0)

#print axioms product_balance
#print axioms prime_to_factor
#print axioms scalar_product_det
#print axioms prime_to_scalar
#print axioms prime_to_weak_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantDivisor
