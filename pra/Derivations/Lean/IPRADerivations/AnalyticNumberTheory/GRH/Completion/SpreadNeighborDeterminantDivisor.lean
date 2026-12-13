import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSignedScalar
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
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_det)
open GaussianRationalReciprocal (power power_zero power_succ subst_power)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul natural_point_one
  natural_point_add natural_point_zero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open SourceCoefficientReductionSignedScalar (signed subst_signed recode_code signed_mul signed_congr_parts
  signed_zero signed_one signed_add signed_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_sub' eq_one_of_coprime_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator pair stored in a signed integer code. -/
theorem signed_parts (a b : PTm n) :
    Γ ⊢[PRAAx] fstT (fstT (signed a b)) ≐ pairT (monus a b) (monus b a) :=
  (congrFst ((fst_pair _ _).eqTrans (recode_code _))).eqTrans (fst_pair _ _)

/-- Two signed codes are equal only if the two differences agree. -/
theorem signed_balance {a b c d : PTm n} (h : Γ ⊢[PRAAx] signed a b ≐ signed c d) :
    Γ ⊢[PRAAx] a + d ≐ c + b := by
  have e : Γ ⊢[PRAAx] pairT (monus a b) (monus b a) ≐ pairT (monus c d) (monus d c) :=
    (signed_parts a b).eqSymm.eqTrans ((congrFst (congrFst h)).eqTrans (signed_parts c d))
  have u : Γ ⊢[PRAAx] monus a b ≐ monus c d :=
    (fst_pair _ _).eqSymm.eqTrans ((congrFst e).eqTrans (fst_pair _ _))
  have v : Γ ⊢[PRAAx] monus b a ≐ monus d c :=
    (snd_pair _ _).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair _ _))
  have m1 := monus_max (Γ := Γ) a b
  have m2 := monus_max (Γ := Γ) c d
  ipra_lc natEq m2 - natEq m1 + natEq u - natEq v

variable {R B m D K c e p a b : PTm n}

/-! ### Products of signed codes

These statements do not mention tables. They apply to the determinant of a product in
either product formalism once that determinant is written as a product of two codes. -/

/-- If `(a − b)(c − e) = K` as signed codes, then `K + a e + b c = a c + b e`. -/
theorem scalar_balance (h : Γ ⊢[PRAAx] qmul (signed a b) (signed c e) ≐ signed K zero) :
    Γ ⊢[PRAAx] K + (a*e + b*c) ≐ a*c + b*e := by
  have E := h.eqSymm.eqTrans (signed_mul a b c e)
  exact (signed_balance E).eqTrans (add_zero _)

/-- A common divisor of both parts of the first factor divides the product. Since one of
`a ∸ b`, `b ∸ a` is zero, this says that the absolute value of `a − b` divides `K`. -/
theorem scalar_divisor (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (h : Γ ⊢[PRAAx] qmul (signed a b) (signed c e) ≐ signed K zero)
    (hu : Γ ⊢[PRAAx] dvd p (monus a b)) (hv : Γ ⊢[PRAAx] dvd p (monus b a)) :
    Γ ⊢[PRAAx] dvd p K := by
  have bal := scalar_balance h
  ipra_rcases le_total b a as l | l with [hp,bal,hu,hv]
  · have ea := eq_add_of_le l
    have t : (le b a :: Γ) ⊢[PRAAx] K + monus a b*e ≐ monus a b*c := by
      ipra_lc natEq bal - Groth.ι (Q.mk _ e) * natEq ea + Groth.ι (Q.mk _ c) * natEq ea
    exact dvd_sub' hp (dvd_congr t.eqSymm (dvd_mul' hp c hu)) (dvd_mul' hp e hu)
  · have eb := eq_add_of_le l
    have t : (le a b :: Γ) ⊢[PRAAx] K + monus b a*c ≐ monus b a*e := by
      ipra_lc natEq bal - Groth.ι (Q.mk _ c) * natEq eb + Groth.ι (Q.mk _ e) * natEq eb
    exact dvd_sub' hp (dvd_congr t.eqSymm (dvd_mul' hp e hv)) (dvd_mul' hp c hv)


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

private theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem natural_signed (a : PTm n) : Γ ⊢[PRAAx] naturalPoint a ≐ signed a zero := by
  ipra_induct a using [subst_naturalPoint,subst_signed]
  · exact natural_point_zero.eqTrans signed_zero.eqSymm
  · ipra_step [ih] using [subst_naturalPoint,subst_signed]
    ipra_rw [succ_eq_add_one (var 0 : PTm (n+1))] using [subst_signed,subst_naturalPoint]
    exact (natural_point_add (var 0) one).eqSymm.eqTrans
      ((qadd_congr ih (natural_point_one.eqTrans signed_one.eqSymm)).eqTrans
        ((signed_add _ _ _ _).eqTrans (signed_congr (by ipra_ring))))

/-- The power of a natural point is the natural point of the power. -/
theorem natural_power (N m : PTm n) :
    Γ ⊢[PRAAx] power (naturalPoint N) m ≐ naturalPoint (pw N m) := by
  ipra_induct m using [subst_power,subst_naturalPoint]
  · exact (power_zero _).eqTrans (natural_point_one.eqSymm.eqTrans (natural_congr (pw_zero _).eqSymm))
  · ipra_step [ih] using [subst_power,subst_naturalPoint]
    exact (power_succ _ _).eqTrans ((qmul_congr ih (.eqRefl _)).eqTrans
      ((natural_point_mul _ _).eqTrans (natural_congr (pw_succ _ _).eqSymm)))

/-- If `R B` is `N` times the identity on the square of size `m`, its determinant is `N^m`. -/
theorem scalar_product_det
    (h : Γ ⊢[PRAAx] scalarCellsEqual (matrixProduct R B m) (diagonal (naturalPoint N) m m) m) :
    Γ ⊢[PRAAx] scalarDet (matrixProduct R B m) m ≐ signed (pw N m) zero :=
  (scalar_det_congr _ _ m h).eqTrans ((diagonal_det (naturalPoint N) m m (le_refl m)).eqTrans
    ((natural_power N m).eqTrans (natural_signed _)))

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
      ((natural_power N m).eqTrans (natural_signed _))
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

#print axioms signed_balance
#print axioms product_balance
#print axioms prime_to_factor
#print axioms scalar_product_det
#print axioms prime_to_scalar
#print axioms prime_to_weak_inverse
#print axioms scalar_divisor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDeterminantDivisor
