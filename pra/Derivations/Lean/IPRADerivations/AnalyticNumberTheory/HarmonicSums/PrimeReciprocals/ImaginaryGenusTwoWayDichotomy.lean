import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageGraph
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiTwo
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.GenusCharacterDichotomy
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.OrderProgramNatEulerBridge
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticTwistMertensUpperBounds
import IPRADerivations.Foundations.RatioExponentBound

/-! # Unconditional non-principal genus realization & full two-way dichotomy for `d = 4c + 1`

Completes the genus-character classification for `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]`
(`prime d`, `d = 4c + 1`), outside `GRH/` with zero `GRH/` direct or transitive imports:

1. **Section 1 (`PureQuadraticDegreeOneSplitting`)**:
   - `disc_parities_one`: `d = 4c + 1 → par d = 1 ∧ par (half d) = 0`.
   - `signBit_d_eq_par_half_of_neg_mul_one`: for odd primes `d < m` with `d ≡ 1 (mod 4)`,
     `rb m (pred m * d) = 1 → signBit d m = par (half m)`.
   - `pureQuadratic_negSquareWitness`: `stdCol two one` satisfies `J² = -d · e` in `pureBasis d`.
   - `pureQuadratic_degreeOne_signBit_eq_par_half`: at every degree-1 prime kernel of
     `(pureQuadraticOrderProgram d).enlarged` over prime `m > d`, `signBit d m = par (half m)`.
   - `pureQuadratic_degreeOne_modFour_one_rb_one` and
     `pureQuadratic_degreeOne_modFour_three_rb_zero`.

2. **Section 2 (`UnconditionalNonPrincipalGenusRealization`)**:
   - `coprime_four_of_odd`: `par u = 1 → gcd (two * two) u = 1`.
   - `pureQuadratic_degreeOne_kernel_modFourTag`: at every degree-1 prime kernel over prime
     `m > 2`, the kernel class is active and its `modFourTag` equals `rem m (two * two)`.
   - `imaginaryGenus_exists_active_modFour_three`: unconditionally proves that at least one
     active class of `(pureQuadraticOrderProgram d).enlarged` has `modFourTag = 3`.
     If none existed, every degree-1 prime kernel over `m ≥ 2 + d` would force both
     `m ≡ 1 (mod 4)` and `rb d m = 1`, yielding a `natEulerTable` lower bound of exponent
     `two` against `quadSplitPrime_weight_mertens_upper` of exponent `two * phi 4 = 4`,
     contradicting `RatioExponentBound.exponent_le`.

3. **Section 3 (`FullTwoWayGenusDichotomy`)**:
   - `imaginaryGenus_decode_one_modFourTag_three`
   - `imaginaryGenus_nonprincipalCoset_modFourTag_three`
   - `imaginaryGenus_principalCoset_iff_modFourTag_one`
   - `imaginaryGenus_nonprincipalCoset_iff_modFourTag_three`
   - `imaginaryGenus_both_residues_occur` -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_commutative add_congr multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_at matNeg zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalDivision
  (multiply_zero_left multiply_zero_right rationalEq_add_congr rationalEq_add_zero_left
   rationalEq_add_zero_zero rationalEq_multiply_one_right rationalEq_of_eq rationalEq_trans
   subtract_self)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (projection)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_trans matMul matMul_congr_left)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat_at)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (algMul regRep regRep_stdCol stdCol)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (at00 at01 at10 at11 high low square)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (phi_four)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.IndependentSets (half_double_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (mod4_parities odd_of_prime_ne_two)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (sign_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (assumptions signBit)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements
  (minus_one_law rb_of_sign_one rb_of_sign_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ReciprocityClasses (qr_equal_right)
open LeanProofs.IPRA.DiophantineNumberTheory.ResidueCharacter (rb_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.TwoSquaresObstruction (parities_three)
open LeanProofs.IPRA.DiophantineNumberTheory.UnitInvolution (unit_of_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.WilsonProduct (pred_pos)
open LeanProofs.IPRA.Foundations.BoundedReflection (eq_of_eqb)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff mem_or_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight selected)

-- ============================================================================
-- Section 1: Degree-1 prime kernel quadratic splitting for `ℤ[√(-d)]`, `d = 4c + 1`
-- ============================================================================

section PureQuadraticDegreeOneSplitting

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- From `d = 4c + 1`, deduce both `par d = 1` and `par (half d) = 0`. -/
theorem disc_parities_one {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] (par d ≐ one) ⋏ (par (half d) ≐ zero) := by
  have e : Γ ⊢[PRAAx] d ≐ two * (two * c) + one :=
    disc.eqTrans (by ipra_ring : Γ ⊢[PRAAx] two * two * c + one ≐ two * (two * c) + one)
  exact .andI ((congrAp1 parF e).eqTrans (par_double_succ _))
    ((congrAp1 parF ((congrAp1 halfF e).eqTrans (half_double_succ _))).eqTrans (par_double _))

/-- For odd primes `d < m` with `d ≡ 1 (mod 4)`, `rb m (pred m * d) = 1` gives
`signBit d m = par (half m)`. -/
theorem signBit_d_eq_par_half_of_neg_mul_one {d m : PTm n}
    (hd : Γ ⊢[PRAAx] prime d)
    (hoddd : Γ ⊢[PRAAx] par d ≐ one)
    (hhalfd : Γ ⊢[PRAAx] par (half d) ≐ zero)
    (hm : Γ ⊢[PRAAx] prime m)
    (hdm : Γ ⊢[PRAAx] lt d m)
    (hneg : Γ ⊢[PRAAx] rb m (pred m * d) ≐ one) :
    Γ ⊢[PRAAx] signBit d m ≐ par (half m) := by
  have hgt2 : Γ ⊢[PRAAx] lt two m := lt_of_le_of_lt hd.andE₁ hdm
  have hne2 : Γ ⊢[PRAAx] neg (m ≐ two) :=
    .impI (lt_irrefl two _ (lt_congr (.eqRefl two) Prf.hyp0 hgt2.wk))
  have hoddm : Γ ⊢[PRAAx] par m ≐ one := odd_of_prime_ne_two hm hne2
  have hne : Γ ⊢[PRAAx] neg (m ≐ d) :=
    .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 hdm.wk))
  have hp1 : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le (le_of_lt hm.andE₁)
  have hd1 : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le (le_of_lt hd.andE₁)
  have hpm1 : Γ ⊢[PRAAx] pred m ≐ succ (pred (pred m)) := pred_pos (le_of_lt hgt2)
  have hca : Γ ⊢[PRAAx] gcd m (pred m) ≐ one :=
    gcd_comm_one hp1 (unit_of_lt hm hpm1 (Common.pred_lt hp1))
  have hcb : Γ ⊢[PRAAx] gcd m d ≐ one :=
    gcd_comm_one hp1 (unit_of_lt hm hd1 hdm)
  have hmul := rb_mul hm hoddm hpm1 hd1 hca hcb
  have heq_rb : Γ ⊢[PRAAx] rb m (pred m) ≐ rb m d :=
    eq_of_eqb (hmul.eqSymm.eqTrans hneg)
  have hsign : Γ ⊢[PRAAx] signBit m d ≐ par (half m) :=
    ((sign_eq m d).eqTrans (congrMonus (.eqRefl one) heq_rb.eqSymm)).eqTrans
      ((sign_eq m (pred m)).eqSymm.eqTrans (minus_one_law hm hoddm))
  have A : Γ ⊢[PRAAx] assumptions m d :=
    .andI hm (.andI hd (.andI hoddm (.andI hoddd hne)))
  exact (qr_equal_right A hhalfd).eqSymm.eqTrans hsign

/-- `e₁ = (0, 1)ᵀ` satisfies `e₁² + d · e₀ = 0` in `pureBasis d`. -/
theorem pureQuadratic_negSquareWitness (d : PTm n) :
    NegSquareWitness Γ (pureBasis d) (stdCol two zero) two d := by
  let J : PTm n := stdCol two one
  have iJ : Γ ⊢[PRAAx] RationalIntegralBlocks.integerRect J two one :=
    RationalNegacyclic.integer_standard high
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt hz
  have hreg : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two J) (pureCompanion d) two two :=
    matEq_trans (regRep_stdCol (Γ := Γ) (pureBasis d) two one high)
      (RationalMatrixAlgebra.matEq_of_eq (RationalTwoByTwo.second (identityMat two) (pureCompanion d)))
  have hJ_sq : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two J J)
      (matMul (pureCompanion d) J two two one) two one := by
    unfold algMul
    exact matMul_congr_left J two two one hreg
  have hsq : Γ ⊢[PRAAx] matEq
      (matAdd (algMul (pureBasis d) two J J) (scaleMat (natCode d) (stdCol two zero) two one) two one)
      (zeroMat two one) two one := by
    refine matEq_trans (RationalBlockTriangular.matAdd_congr_matEq hJ_sq
      (RationalMatrixAlgebra.matEq_refl _ two one)) ?_
    let M_p : PTm n := matMul (pureCompanion d) J two two one
    let M_s : PTm n := scaleMat (natCode d) (stdCol two zero) two one
    apply RationalTwoByTwo.column_eq
    · have hp0 : Γ ⊢[PRAAx] cell M_p zero zero ≐
          add (multiply scalarZero scalarZero) (multiply (negative (natCode d)) scalarOne) :=
        (RationalTwoByTwo.product_at (pureCompanion d) J low hz).eqTrans
          (RationalTwoByTwo.dot_congr
            (at00 scalarZero (negative (natCode d)) scalarOne scalarZero)
            (at01 scalarZero (negative (natCode d)) scalarOne scalarZero)
            (RationalStarAlgebraTraceForm.stdCol_off two one zero low high hne)
            (RationalStarAlgebraTraceForm.stdCol_diag two one one high high (.eqRefl _)))
      have hs0 : Γ ⊢[PRAAx] cell M_s zero zero ≐
          multiply (natCode d) scalarOne :=
        (scaleMat_at (natCode d) (stdCol two zero) two one zero zero low hz).eqTrans
          (multiply_congr (.eqRefl _)
            (RationalStarAlgebraTraceForm.stdCol_diag two zero zero low low (.eqRefl _)))
      have hcell0 : Γ ⊢[PRAAx]
          cell (matAdd M_p M_s two one) zero zero ≐
          add (add (multiply scalarZero scalarZero) (multiply (negative (natCode d)) scalarOne))
            (multiply (natCode d) scalarOne) :=
        (matAdd_at M_p M_s two one zero zero low hz).eqTrans (add_congr hp0 hs0)
      have hL0 : Γ ⊢[PRAAx] rationalEq
          (add (multiply scalarZero scalarZero) (multiply (negative (natCode d)) scalarOne))
          (negative (natCode d)) :=
        rationalEq_trans
          (rationalEq_add_congr
            (rationalEq_of_eq (multiply_zero_left scalarZero))
            (rationalEq_multiply_one_right (negative (natCode d))))
          (rationalEq_add_zero_left (negative (natCode d)))
      have hsum0 : Γ ⊢[PRAAx] rationalEq
          (add (add (multiply scalarZero scalarZero) (multiply (negative (natCode d)) scalarOne))
            (multiply (natCode d) scalarOne))
          scalarZero :=
        rationalEq_trans
          (rationalEq_add_congr hL0 (rationalEq_multiply_one_right (natCode d)))
          (rationalEq_of_eq ((add_commutative (negative (natCode d)) (natCode d)).eqTrans
            (subtract_self (natCode d))))
      exact rationalEq_trans (rationalEq_of_eq hcell0)
        (rationalEq_trans hsum0 (rationalEq_of_eq (zeroMat_at two one zero zero low hz).eqSymm))
    · have hp1 : Γ ⊢[PRAAx] cell M_p one zero ≐
          add (multiply scalarOne scalarZero) (multiply scalarZero scalarOne) :=
        (RationalTwoByTwo.product_at (pureCompanion d) J high hz).eqTrans
          (RationalTwoByTwo.dot_congr
            (at10 scalarZero (negative (natCode d)) scalarOne scalarZero)
            (at11 scalarZero (negative (natCode d)) scalarOne scalarZero)
            (RationalStarAlgebraTraceForm.stdCol_off two one zero low high hne)
            (RationalStarAlgebraTraceForm.stdCol_diag two one one high high (.eqRefl _)))
      have hs1 : Γ ⊢[PRAAx] cell M_s one zero ≐
          multiply (natCode d) scalarZero :=
        (scaleMat_at (natCode d) (stdCol two zero) two one one zero high hz).eqTrans
          (multiply_congr (.eqRefl _)
            (RationalStarAlgebraTraceForm.stdCol_off two zero one high low (Order.ne_symm hne)))
      have hcell1 : Γ ⊢[PRAAx]
          cell (matAdd M_p M_s two one) one zero ≐
          add (add (multiply scalarOne scalarZero) (multiply scalarZero scalarOne))
            (multiply (natCode d) scalarZero) :=
        (matAdd_at M_p M_s two one one zero high hz).eqTrans (add_congr hp1 hs1)
      have hL1 : Γ ⊢[PRAAx] rationalEq
          (add (multiply scalarOne scalarZero) (multiply scalarZero scalarOne))
          scalarZero :=
        rationalEq_add_zero_zero
          (rationalEq_of_eq (multiply_zero_right scalarOne))
          (rationalEq_of_eq (multiply_zero_left scalarOne))
      have hsum1 : Γ ⊢[PRAAx] rationalEq
          (add (add (multiply scalarOne scalarZero) (multiply scalarZero scalarOne))
            (multiply (natCode d) scalarZero))
          scalarZero :=
        rationalEq_add_zero_zero hL1
          (rationalEq_of_eq (multiply_zero_right (natCode d)))
      exact rationalEq_trans (rationalEq_of_eq hcell1)
        (rationalEq_trans hsum1 (rationalEq_of_eq (zeroMat_at two one one zero high hz).eqSymm))
  exact ⟨J, iJ, hsq⟩

/-- At every degree-1 prime kernel of `(pureQuadraticOrderProgram d).enlarged` over
prime `m > d` (`prime d`, `d = 4c + 1`), `signBit d m = par (half m)`. -/
theorem pureQuadratic_degreeOne_signBit_eq_par_half {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hdm : lt d m ∈ theory M x)
    (k : PrimeKernel M x (pureQuadraticOrderProgram d).enlarged.E two m T)
    (hdeg : (kernelDegree (pureQuadraticOrderProgram d).enlarged.E (identityMat two) two T m ≐ m)
      ∈ theory M x) :
    (signBit d m ≐ par (half m)) ∈ theory M x := by
  let q := pureQuadraticOrderProgram d
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have hw : Supported (theory M x) (fun Γ => NegSquareWitness Γ q.E q.e q.d d) :=
    Supported.pure fun _ => pureQuadratic_negSquareWitness d
  have hneg := rb_neg_mul_one_of_negSquareWitness q ord_q hm k hdeg hw
  ipra_derive [hd, disc, hm, hdm, hneg]
  have hp := disc_parities_one disc
  exact signBit_d_eq_par_half_of_neg_mul_one hd hp.andE₁ hp.andE₂ hm hdm hneg

/-- Degree-1 prime kernels with `m ≡ 1 (mod 4)` (`m > d`, `prime d`, `d = 4c + 1`)
satisfy `rb d m = 1`. -/
theorem pureQuadratic_degreeOne_modFour_one_rb_one {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hdm : lt d m ∈ theory M x)
    (hm4 : (rem m (two * two) ≐ one) ∈ theory M x)
    (k : PrimeKernel M x (pureQuadraticOrderProgram d).enlarged.E two m T)
    (hdeg : (kernelDegree (pureQuadraticOrderProgram d).enlarged.E (identityMat two) two T m ≐ m)
      ∈ theory M x) :
    (rb d m ≐ one) ∈ theory M x := by
  have hsign := pureQuadratic_degreeOne_signBit_eq_par_half hd disc hm hdm k hdeg
  ipra_derive [hsign, hm4]
  exact rb_of_sign_zero (hsign.eqTrans (mod4_parities hm4).andE₂)

/-- Degree-1 prime kernels with `m ≡ 3 (mod 4)` (`m > d`, `prime d`, `d = 4c + 1`)
satisfy `rb d m = 0`. -/
theorem pureQuadratic_degreeOne_modFour_three_rb_zero {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hdm : lt d m ∈ theory M x)
    (hm4 : (rem m (two * two) ≐ succ two) ∈ theory M x)
    (k : PrimeKernel M x (pureQuadraticOrderProgram d).enlarged.E two m T)
    (hdeg : (kernelDegree (pureQuadraticOrderProgram d).enlarged.E (identityMat two) two T m ≐ m)
      ∈ theory M x) :
    (rb d m ≐ zero) ∈ theory M x := by
  have hsign := pureQuadratic_degreeOne_signBit_eq_par_half hd disc hm hdm k hdeg
  ipra_derive [hsign, hm4]
  exact rb_of_sign_one (hsign.eqTrans (parities_three hm4).andE₂)

end PureQuadraticDegreeOneSplitting

-- ============================================================================
-- Section 2: Unconditional realization of the non-principal genus coset (`mod 4 = 3`)
-- ============================================================================

section UnconditionalNonPrincipalGenusRealization

private theorem le_two_of_dvd_two {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm n}
    (hdvd : Γ ⊢[PRAAx] dvd g two) : Γ ⊢[PRAAx] le g two := by
  have hd2 : Γ ⊢[PRAAx] two ≐ g * quo two g :=
    (div_mod_eq two g).eqTrans ((congrAdd (.eqRefl _) hdvd).eqTrans (add_zero _))
  have hqp : Γ ⊢[PRAAx] le one (quo two g) := by
    refine .orE (zero_or_succ (quo two g)) ?_ ?_
    · exact .botE _ (succ_ne_zero (hd2.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ _)
  exact le_congr (Common.mul_one_right g) hd2.eqSymm (Common.mul_le_mul (le_refl g) hqp)

/-- Every odd natural term is coprime to `4 = two * two`. -/
theorem coprime_four_of_odd {n : ℕ} {Γ : List (Fm PTm n)} {u : PTm n}
    (hodd : Γ ⊢[PRAAx] par u ≐ one) :
    Γ ⊢[PRAAx] gcd (two * two) u ≐ one := by
  have h2_ndvd : Γ ⊢[PRAAx] neg (dvd two u) := .impI <| by
    have hdu : (dvd two u :: Γ) ⊢[PRAAx] u ≐ two * quo u two :=
      (div_mod_eq u two).eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))
    have hpar0 : (dvd two u :: Γ) ⊢[PRAAx] par u ≐ zero :=
      (congrAp1 parF hdu).eqTrans (par_double _)
    exact succ_ne_zero (a := zero) (hodd.wk.eqSymm.eqTrans hpar0)
  have h4eq : Γ ⊢[PRAAx] two * two ≐ pw two two :=
    ((pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))).eqSymm
  have hcop : Γ ⊢[PRAAx] gcd two u ≐ one := by
    have hg : Γ ⊢[PRAAx] dvd (gcd two u) two ⋏ dvd (gcd two u) u := Gcd.gcd_dvd_all two u
    ipra_rcases zero_or_succ (gcd two u) as z0 | s0 with [hg, h2_ndvd]
    · have h0 := (Division.rem_by_zero two).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl two) z0.eqSymm).eqTrans hg.andE₁)
      exact .botE _ (succ_ne_zero h0)
    · ipra_rcases zero_or_succ (pred (gcd two u)) as z1 | s1 with [hg, h2_ndvd, s0]
      · exact s0.eqTrans (congrSucc z1)
      · have hle2 := le_two_of_dvd_two hg.andE₁
        have hge2 := le_congr (.eqRefl two) (s0.eqTrans (congrSucc s1)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
        have hg2 := le_antisymm hle2 hge2
        exact .botE _ (h2_ndvd.impE ((congrAp2 remF (.eqRefl u) hg2.eqSymm).eqTrans hg.andE₂))
  have hpow := DiophantineNumberTheory.Coprime.coprime_pow_left hcop two
  exact (Gcd.congrGcd h4eq (.eqRefl u)).eqTrans hpow

private theorem inst2_modFourTag_eq (u v : PTm 1) : inst2 modFourTag u v = rem u (two * two) := by
  simp only [modFourTag, inst2, rem, subst_ap2, Syn.subst_var, Matrix.cons_val_zero,
    PTm.subst_mul, PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem two_le_pow_two_ge_four {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm n}
    (hL : Γ ⊢[PRAAx] le two L) :
    Γ ⊢[PRAAx] le (two * two) (pw two L) := by
  have hsplit : Γ ⊢[PRAAx] L ≐ two + monus L two := eq_add_of_le hL
  have hpw_split : Γ ⊢[PRAAx] pw two L ≐ pw two two * pw two (monus L two) :=
    (Combinatorics.BinomialTheorem.congrPw (.eqRefl two) hsplit).eqTrans (pw_add two two (monus L two))
  have hpw22 : Γ ⊢[PRAAx] pw two two ≐ two * two :=
    (pw_succ two one).eqTrans (congrMul (pw_one two) (.eqRefl two))
  exact le_congr (Common.mul_one_right (two * two)) hpw_split.eqSymm
    (Common.mul_le_mul (le_congr (.eqRefl _) hpw22.eqSymm (le_refl (two * two)))
      (pw_one_le Common.one_le_two (monus L two)))

private theorem cutoff_two_le_prf {n : ℕ} {Γ : List (Fm PTm n)} (X : PTm n) :
    Γ ⊢[PRAAx] le two (succ (succ X)) :=
  (succ_monus_succ one (succ X)).eqTrans ((succ_monus_succ zero X).eqTrans (zero_le X))

private theorem cutoff_add_monus_pow_prf {n : ℕ} {Γ : List (Fm PTm n)} (X : PTm n) :
    Γ ⊢[PRAAx] two + monus (pw two (succ (succ X))) two ≐ pw two (succ (succ X)) := by
  have h24 : Γ ⊢[PRAAx] le two (two * two) :=
    le_congr (.eqRefl two) (by ipra_ring : Γ ⊢[PRAAx] succ (succ two) ≐ two * two)
      (le_trans (le_succ_self two) (le_succ_self (succ two)))
  exact (eq_add_of_le (le_trans h24 (two_le_pow_two_ge_four (cutoff_two_le_prf X)))).eqSymm

private theorem rem_one_four_prf {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] rem (one : PTm n) (two * two) ≐ one :=
  (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two
    (le_congr (.eqRefl two) (by ipra_ring : Γ ⊢[PRAAx] succ (succ two) ≐ two * two)
      (le_trans (le_succ_self two) (le_succ_self (succ two))))))
    (le_of_eq_add (d := two) (by ipra_ring))).andE₂

private theorem enlarged_d_eq_ig (r : OrderProgram) : r.enlarged.d = r.d := rfl

private theorem pureQuadratic_d_eq_two_ig (d : PTm 1) :
    (pureQuadraticOrderProgram d).d = two := rfl

private theorem pureQuadratic_enlarged_d_eq_two_ig (d : PTm 1) :
    (pureQuadraticOrderProgram d).enlarged.d = two :=
  (enlarged_d_eq_ig (pureQuadraticOrderProgram d)).trans (pureQuadratic_d_eq_two_ig d)

private theorem pureQuadratic_modFour_normTag_enlarged_ig (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    NormTag M x q.enlarged.E q.enlarged.d (two * two) modFourTag :=
  (congrArg
    (fun d₀ => NormTag M x (pureQuadraticOrderProgram d).enlarged.E d₀ (two * two) modFourTag)
    (pureQuadratic_enlarged_d_eq_two_ig d).symm).mp
    (pureQuadratic_enlarged_modFour_normTag M x disc)

private theorem pureQuadratic_enlarged_multiple_two_ig {M : PRAModel} {x : M.V} {d m : PTm 1}
    (ord_q : orderData (pureQuadraticOrderProgram d).E (pureQuadraticOrderProgram d).e
      (pureQuadraticOrderProgram d).d (pureQuadraticOrderProgram d).D ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D
      (m * classDenominator two q.enlarged.D) :=
  (congrArg
    (fun d₀ => ClassPresentations M x (pureQuadraticOrderProgram d).enlarged.E
      (pureQuadraticOrderProgram d).enlarged.e (pureQuadraticOrderProgram d).enlarged.d
      (pureQuadraticOrderProgram d).enlarged.D
      (m * classDenominator d₀ (pureQuadraticOrderProgram d).enlarged.D))
    (pureQuadratic_enlarged_d_eq_two_ig d)).mp
    (OrderProgram.enlarged_multiple (p := pureQuadraticOrderProgram d) ord_q hm)

private theorem active_and_modFourTag_of_kernel {M : PRAModel} {x : M.V}
    {E e d₀ D T m k_q : PTm 1}
    (ord_qe : orderData E e d₀ D ∈ theory M x)
    (pres_q : ClassPresentations M x E e d₀ D k_q)
    (h4k : dvd (two * two) k_q ∈ theory M x)
    (nt : NormTag M x E d₀ (two * two) modFourTag)
    (hm : prime m ∈ theory M x)
    (hgt2 : lt two m ∈ theory M x)
    (it : RationalIntegralBlocks.integerRect T d₀ one ∈ theory M x)
    (hdeg : (kernelDegree E (identityMat d₀) d₀ T m ≐ m) ∈ theory M x) :
    let F := classResidueTag E e d₀ D k_q modFourTag
    let j := kernelAddress E e d₀ D T m (classIndex E e d₀ D (identityMat d₀))
    (classBit E e d₀ D j ≐ one) ∈ theory M x ∧
    (inst2 F j (var 0) ≐ rem m (two * two)) ∈ theory M x := by
  intro F j
  have hm1 : le one m ∈ theory M x := ipra_fact [hm] => le_of_lt hm.andE₁
  have hfull : fullIdeal E (idealKernel E (identityMat d₀) d₀ T m) d₀ ∈ theory M x := by
    ipra_derive [ord_qe, it, hm1]
    exact kernel_full ord_qe (order_ideal ord_qe) it hm1
  have hact_idx : (classBit E e d₀ D
      (classIndex E e d₀ D (idealKernel E (identityMat d₀) d₀ T m)) ≐ one) ∈ theory M x := by
    ipra_derive [ord_qe, hfull]
    exact (class_list ord_qe hfull).andE₂.andE₁
  have hj_eq : (j ≐ classIndex E e d₀ D
      (idealKernel E (identityMat d₀) d₀ T m)) ∈ theory M x := by
    ipra_derive [ord_qe, it, hm1]
    exact kernel_on_class ord_qe (order_ideal ord_qe) it hm1
  have hj_act : (classBit E e d₀ D j ≐ one) ∈ theory M x := by
    ipra_derive [hact_idx, hj_eq]
    have hcb := (by
      ipra_congr (classBit (var 1) (var 2) (var 3) (var 4) (var 0) : PTm 5)
        with [hj_eq, .eqRefl E, .eqRefl e, .eqRefl d₀, .eqRefl D] using [subst_classBit]
      : [classBit E e d₀ D (classIndex E e d₀ D (idealKernel E (identityMat d₀) d₀ T m)) ≐ one,
         j ≐ classIndex E e d₀ D (idealKernel E (identityMat d₀) d₀ T m)] ⊢[PRAAx]
        classBit E e d₀ D j ≐ classBit E e d₀ D (classIndex E e d₀ D (idealKernel E (identityMat d₀) d₀ T m)))
    exact hcb.eqTrans hact_idx
  have hcop_m : (gcd (two * two) m ≐ one) ∈ theory M x := by
    ipra_derive [hm, hgt2]
    have hne2 : _ ⊢[PRAAx] neg (m ≐ two) :=
      .impI (lt_irrefl two _ (lt_congr (.eqRefl two) Prf.hyp0 hgt2.wk))
    exact coprime_four_of_odd (odd_of_prime_ne_two hm hne2)
  have hcop_deg : (gcd (two * two) (kernelDegree E (identityMat d₀) d₀ T m) ≐ one) ∈ theory M x := by
    ipra_derive [hcop_m, hdeg]
    exact (Gcd.congrGcd (.eqRefl (two * two)) hdeg).eqTrans hcop_m
  have hker := NormTag.kernel nt pres_q ord_qe h4k it hm1 hcop_deg
  dsimp only at hker
  rw [inst2_modFourTag_eq] at hker
  exact ⟨hj_act, ipra_fact [hker, hdeg] => hker.eqTrans (congrAp2 remF hdeg (.eqRefl (two * two)))⟩

/-- Every degree-1 prime kernel of `(pureQuadraticOrderProgram d).enlarged` over an odd
prime `m > 2` produces an active class whose `modFourTag` equals `rem m (two * two)`. -/
theorem pureQuadratic_degreeOne_kernel_modFourTag {M : PRAModel} {x : M.V}
    {c d m T : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (hgt2 : lt two m ∈ theory M x)
    (it : RationalIntegralBlocks.integerRect T two one ∈ theory M x)
    (hdeg : (kernelDegree (pureQuadraticOrderProgram d).enlarged.E (identityMat two) two T m ≐ m)
      ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let j := kernelAddress q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D T m
      (classIndex q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D (identityMat q.enlarged.d))
    q.enlarged.Active M x j ∧ (inst2 F j (var 0) ≐ rem m (two * two)) ∈ theory M x := by
  intro q k_q F j
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have pres_q := pureQuadratic_enlarged_multiple_two_ig ord_q (of_derivation (M := M) (x := x) .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (dvd_of_multiple (k := classDenominator two q.enlarged.D) (.eqRefl _))
  have it' : RationalIntegralBlocks.integerRect T q.enlarged.d one ∈ theory M x :=
    (congrArg (fun d₀ => RationalIntegralBlocks.integerRect T d₀ one ∈ theory M x)
      (pureQuadratic_enlarged_d_eq_two_ig d).symm).mp it
  have hdeg' : (kernelDegree q.enlarged.E (identityMat q.enlarged.d) q.enlarged.d T m ≐ m) ∈ theory M x :=
    (congrArg (fun d₀ => (kernelDegree q.enlarged.E (identityMat d₀) d₀ T m ≐ m) ∈ theory M x)
      (pureQuadratic_enlarged_d_eq_two_ig d).symm).mp hdeg
  exact active_and_modFourTag_of_kernel ord_qe pres_q h4k
    (pureQuadratic_modFour_normTag_enlarged_ig M x disc) hm hgt2 it' hdeg'

private theorem quadSplit_four_mertens_upper_prf {Γ : List (Fm PTm 1)} {N₀ L d : PTm 1}
    (hd : Γ ⊢[PRAAx] prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hL : Γ ⊢[PRAAx] le one L)
    (hN : Γ ⊢[PRAAx] le (two + N₀) (pw two L)) :
    Γ ⊢[PRAAx]
      le (pw (weight natEulerTable quadSplitPrimeSelector N₀ (pairT d (two * two))) (two * two))
         (quadTwistMertensConst (two * two) d * L *
            pw (denominator natEulerTable N₀ (pairT d (two * two))) (two * two)) := by
  have h4pos : Γ ⊢[PRAAx] le one (two * two) := pos_four_ig
  have hcop : Γ ⊢[PRAAx] gcd (two * two) d ≐ one := coprime_four_of_odd hodd
  have hi_raw := quadSplitPrime_weight_mertens_upper h4pos hd hodd hcop hL hN
  have h4eq : Γ ⊢[PRAAx] two * two ≐ PhiTwo.four := by ipra_ring
  have hphi4 : Γ ⊢[PRAAx] two * Totient.phi (two * two) ≐ two * two :=
    congrMul (.eqRefl two) ((congrAp2 (sumF Totient.totBody) h4eq h4eq).eqTrans phi_four)
  exact le_congr
    (congrAp2 powF hphi4 (.eqRefl _))
    (congrMul (.eqRefl _) (congrAp2 powF hphi4 (.eqRefl _)))
    hi_raw

private theorem quadSplit_four_upper_in_model {M : PRAModel} {x : M.V} {N₀ L d : PTm 1}
    (hd : prime d ∈ theory M x)
    (hodd : (par d ≐ one) ∈ theory M x)
    (hL : le one L ∈ theory M x)
    (hN : le (two + N₀) (pw two L) ∈ theory M x) :
    le (pw (weight natEulerTable quadSplitPrimeSelector N₀ (pairT d (two * two))) (two * two))
       (quadTwistMertensConst (two * two) d * L *
          pw (denominator natEulerTable N₀ (pairT d (two * two))) (two * two)) ∈ theory M x := by
  ipra_derive [hd, hodd, hL, hN]
  exact quadSplit_four_mertens_upper_prf hd hodd hL hN

private theorem impossible_exponent_four_le_two {M : PRAModel} {x : M.V}
    {W D_N A B₁ L : PTm 1}
    (hpos : le one D_N ∈ theory M x)
    (hgrow : le D_N W ∈ theory M x)
    (hcut : lt (A * pw (A * B₁) two) L ∈ theory M x)
    (lo : le (L * pw D_N two) (A * pw W two) ∈ theory M x)
    (hi : le (pw W (two * two)) (B₁ * L * pw D_N (two * two)) ∈ theory M x) :
    False := by
  have hbad : le (two * two) two ∈ theory M x := by
    ipra_derive [hpos, hgrow, hcut, lo, hi]
    exact Foundations.RatioExponentBound.exponent_le hpos hgrow hcut lo hi
  have hbot : Fm.bot ∈ theory M x := by
    ipra_derive [hbad]
    have hlt24 : [le (two * two) two] ⊢[PRAAx] lt (two : PTm 1) (two * two) :=
      le_of_eq_add (d := one) (by ipra_ring)
    exact le_lt_absurd _ hbad hlt24
  exact (mem_neg_iff.mp (of_derivation (M := M) (x := x) .nil (.impI Prf.hyp0))) hbot

private theorem congrRb_ig {n : ℕ} {Γ : List (Fm PTm n)} {p p' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] rb p a ≐ rb p' a' := by
  unfold rb Foundations.BoundedReflection.exB Foundations.BoundedReflection.allB
  exact congrMonus (.eqRefl one) (congrAp2 (prodF _) hp (Common.congrPairT hp ha))

/-- **Unconditional realization of the non-principal genus coset**: for every prime
`d = 4c + 1`, there exists an active class of `(pureQuadraticOrderProgram d).enlarged`
whose `modFourTag` equals `3`. -/
theorem imaginaryGenus_exists_active_modFour_three {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    ∃ a : PTm 1, q.enlarged.Active M x a ∧ (inst2 F a (var 0) ≐ succ two) ∈ theory M x := by
  intro q k_q F
  by_contra hno
  have hall_one : ∀ a : PTm 1, q.enlarged.Active M x a → (inst2 F a (var 0) ≐ one) ∈ theory M x := by
    intro a ha
    rcases imaginaryGenus_modFour_dichotomy hd disc ha with h1 | h3
    · exact h1
    · exact False.elim (hno ⟨a, ha, h3⟩)
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have hdB : le d (succ d) ∈ theory M x := of_derivation (M := M) (x := x) .nil (le_succ_self d)
  let A : PTm 1 := lowerCoefficient q.enlarged.e q.d q.enlarged.D d
  let B₁ : PTm 1 := quadTwistMertensConst (two * two) d
  let X : PTm 1 := A * pw (A * B₁) two
  let L : PTm 1 := succ (succ X)
  let N : PTm 1 := monus (pw two L) two
  have hL : le two L ∈ theory M x := of_derivation (M := M) (x := x) .nil (cutoff_two_le_prf X)
  have hL1 : le one L ∈ theory M x := ipra_fact [hL] => le_trans Common.one_le_two hL
  have hcut : lt X L ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (le_succ_self (succ X))
  have hN : (two + N ≐ pw two L) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (cutoff_add_monus_pow_prf X)
  have hN_le : le (two + N) (pw two L) ∈ theory M x :=
    ipra_fact [hN] => le_congr (.eqRefl _) hN (le_refl _)
  have hmult : le q.d two ∈ theory M x :=
    (congrArg (fun d₀ => le d₀ two ∈ theory M x) (pureQuadratic_d_eq_two_ig d).symm).mp
      (of_derivation (M := M) (x := x) .nil (le_refl two))
  have lo := orderProgram_kernel_natEuler_lower q quadSplitPrimeSelector
    (L := L) (B := d) (N := N) (y := pairT d (two * two)) (mult := two)
    ord_q hL hN hmult (fun j₀ m T hm_eq hp hge pk hker => by
      have hm_prime : prime m ∈ theory M x :=
        ipra_fact [hm_eq, hp] => AnalyticNumberTheory.Valuation.prime_congr hm_eq.eqSymm hp
      have hm_ge : le (two + d) m ∈ theory M x :=
        ipra_fact [hm_eq, hge] => le_congr (.eqRefl _) hm_eq.eqSymm hge
      have hdm : lt d m ∈ theory M x := by
        ipra_derive [hm_ge]
        exact lt_of_lt_of_le (le_of_eq_add (d := one) (by ipra_ring)) hm_ge
      have hgt2 : lt two m ∈ theory M x :=
        ipra_fact [hd, hdm] => lt_of_le_of_lt hd.andE₁ hdm
      have pk' : PrimeKernel M x q.enlarged.E two m T :=
        (congrArg (fun d₀ => PrimeKernel M x q.enlarged.E d₀ m T)
          (pureQuadratic_d_eq_two_ig d)).mp pk
      have hker' : (kernelDegree q.enlarged.E (identityMat two) two T m ≐ m) ∈ theory M x :=
        (congrArg (fun d₀ => (kernelDegree q.enlarged.E (identityMat d₀) d₀ T m ≐ m) ∈ theory M x)
          (pureQuadratic_d_eq_two_ig d)).mp hker
      obtain ⟨hj_act, hj_tag⟩ := pureQuadratic_degreeOne_kernel_modFourTag hd disc hm_prime hgt2 pk'.integral hker'
      have hj_one := hall_one _ hj_act
      have hrem_m1 : (rem m (two * two) ≐ one) ∈ theory M x :=
        ipra_fact [hj_tag, hj_one] => hj_tag.eqSymm.eqTrans hj_one
      have hrem_j1 : (rem (succ (succ j₀)) (two * two) ≐ rem one (two * two)) ∈ theory M x :=
        ipra_fact [hm_eq, hrem_m1] =>
          ((congrAp2 remF hm_eq.eqSymm (.eqRefl _)).eqTrans hrem_m1).eqTrans rem_one_four_prf.eqSymm
      have hrb_m := pureQuadratic_degreeOne_modFour_one_rb_one hd disc hm_prime hdm hrem_m1 pk' hker'
      have hrb_j : (rb d (succ (succ j₀)) ≐ one) ∈ theory M x :=
        ipra_fact [hm_eq, hrb_m] => (congrRb_ig (.eqRefl d) hm_eq.eqSymm).eqTrans hrb_m
      exact selected_quadSplitPrimeSelector_of_frob hp hd hdB hge hrem_j1 hrb_j)
  have hodd_d : (par d ≐ one) ∈ theory M x := ipra_fact [disc] => (disc_parities_one disc).andE₁
  have hi := quadSplit_four_upper_in_model hd hodd_d hL1 hN_le
  exact impossible_exponent_four_le_two
    (Foundations.WeightedSelection.positive (D := M) (x := x) natEulerTable N (pairT d (two * two)))
    (Foundations.WeightedSelection.denominator_le (D := M) (x := x) natEulerTable quadSplitPrimeSelector N (pairT d (two * two)))
    hcut lo hi

end UnconditionalNonPrincipalGenusRealization

-- ============================================================================
-- Section 3: Full unconditional two-way genus dichotomy (`prime d`, `d = 4c + 1`)
-- ============================================================================

section FullTwoWayGenusDichotomy

/-- Unconditionally, the unique non-principal norm coset `Q.decode one` has `modFourTag = 3`. -/
theorem imaginaryGenus_decode_one_modFourTag_three {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let Q := orbitQuotient p.enlarged q.enlarged U k_q
    (inst2 F (Q.decode one) (var 0) ≐ succ two) ∈ theory M x := by
  intro p q k_p k_q ν U F Q
  obtain ⟨a, ha, h3⟩ := imaginaryGenus_exists_active_modFour_three hd disc
  exact (imaginaryGenus_modFour_three_nonprincipalCoset hd disc ha h3).2

/-- Every active class in the unique non-principal norm coset `Q.label a = 1`
has `modFourTag = 3`. -/
theorem imaginaryGenus_nonprincipalCoset_modFourTag_three {M : PRAModel} {x : M.V}
    {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a)
    (h1 :
      let p := imaginaryGenusOrderProgram d
      let q := pureQuadraticOrderProgram d
      let k_p := classDenominator p.d p.enlarged.D
      let k_q := (two * two) * classDenominator two q.enlarged.D
      let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
      let U := normReader p.enlarged q.enlarged ν two k_p
      ((orbitQuotient p.enlarged q.enlarged U k_q).label a ≐ one) ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    (inst2 F a (var 0) ≐ succ two) ∈ theory M x := by
  intro q k_q F
  let p := imaginaryGenusOrderProgram d
  let k_p := classDenominator p.d p.enlarged.D
  let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
  let U := normReader p.enlarged q.enlarged ν two k_p
  let Q := orbitQuotient p.enlarged q.enlarged U k_q
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hcard : (Q.card ≐ two) ∈ theory M x := imaginaryGenus_orbitQuotient_card_eq hd disc
  have hlt1 : lt one Q.card ∈ theory M x :=
    ipra_fact [hcard] => lt_congr (.eqRefl one) hcard.eqSymm (le_refl two)
  obtain ⟨hd1_live, hd1_lab⟩ := ClassImage.at_index (d := Q) ord_qe hlt1
  have hQeq : (Q.label a ≐ Q.label (Q.decode one)) ∈ theory M x :=
    ipra_fact [h1, hd1_lab] => h1.eqTrans hd1_lab.eqSymm
  have hGeq := ((ClassImage.equal_tags (b := Q) ord_qe ha hd1_live).mp hQeq).1
  have hFeq := (imaginaryGenus_orbit_locks_modFourTag hd disc ha hd1_live).2 hGeq
  have h3d1 := imaginaryGenus_decode_one_modFourTag_three hd disc
  exact ipra_fact [hFeq, h3d1] => hFeq.eqTrans h3d1

/-- Full two-way characterization of the principal genus coset:
an active class has `Q.label a = 0` iff `modFourTag a = 1`. -/
theorem imaginaryGenus_principalCoset_iff_modFourTag_one {M : PRAModel} {x : M.V}
    {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let Q := orbitQuotient p.enlarged q.enlarged U k_q
    ((Q.label a ≐ zero) ∈ theory M x ↔ (inst2 F a (var 0) ≐ one) ∈ theory M x) := by
  intro p q k_p k_q ν U F Q
  constructor
  · exact imaginaryGenus_principalCoset_modFourTag_one hd disc ha
  · intro h1
    have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
    have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
    have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
    have hcard : (Q.card ≐ two) ∈ theory M x := imaginaryGenus_orbitQuotient_card_eq hd disc
    have hlt_lab : lt (Q.label a) two ∈ theory M x :=
      ipra_fact [h := ClassImage.in_range (d := Q) ord_qe ha, hcard] => lt_congr (.eqRefl _) hcard h
    rcases mem_or_iff.mp (ipra_fact [hlt_lab] => lt_two_cases_ig hlt_lab) with h0 | hlab1
    · exact h0
    · have h3 := imaginaryGenus_nonprincipalCoset_modFourTag_three hd disc ha hlab1
      have hne : neg (one ≐ succ two) ∈ theory M x :=
        of_derivation (M := M) (x := x) .nil (Common.ne_of_lt (le_succ_self two))
      exact False.elim ((mem_neg_iff.mp hne) (ipra_fact [h1, h3] => h1.eqSymm.eqTrans h3))

/-- Full two-way characterization of the non-principal genus coset:
an active class has `Q.label a = 1` iff `modFourTag a = 3`. -/
theorem imaginaryGenus_nonprincipalCoset_iff_modFourTag_three {M : PRAModel} {x : M.V}
    {c d a : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x)
    (ha : (pureQuadraticOrderProgram d).enlarged.Active M x a) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let Q := orbitQuotient p.enlarged q.enlarged U k_q
    ((Q.label a ≐ one) ∈ theory M x ↔ (inst2 F a (var 0) ≐ succ two) ∈ theory M x) := by
  intro p q k_p k_q ν U F Q
  constructor
  · exact imaginaryGenus_nonprincipalCoset_modFourTag_three hd disc ha
  · intro h3
    exact (imaginaryGenus_modFour_three_nonprincipalCoset hd disc ha h3).1

/-- Both mod-4 residue classes `1` and `3` occur unconditionally in the joint
`modFourTag × orbitReader` image of `(pureQuadraticOrderProgram d).enlarged`. -/
theorem imaginaryGenus_both_residues_occur {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := classDenominator p.d p.enlarged.D
    let k_q := (two * two) * classDenominator two q.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (quadraticBlockInvolution two)) (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag
    let G := orbitReader p.enlarged q.enlarged U k_q
    let Q := orbitQuotient p.enlarged q.enlarged U k_q
    (q.enlarged.tagImage F G).Occurs M x one (inst2 G (Q.decode zero) (var 0)) ∧
    (q.enlarged.tagImage F G).Occurs M x (succ two) (inst2 G (Q.decode one) (var 0)) := by
  intro p q k_p k_q ν U F G Q
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have ord_qe := (OrderProgram.enlarged_maximal (p := q) ord_q).data
  have hcard : (Q.card ≐ two) ∈ theory M x := imaginaryGenus_orbitQuotient_card_eq hd disc
  have hlt0 : lt zero Q.card ∈ theory M x :=
    ipra_fact [hcard] => lt_congr (.eqRefl zero) hcard.eqSymm (Common.one_le_two)
  have hlt1 : lt one Q.card ∈ theory M x :=
    ipra_fact [hcard] => lt_congr (.eqRefl one) hcard.eqSymm (le_refl two)
  obtain ⟨hd0_live, hd0_lab⟩ := ClassImage.at_index (d := Q) ord_qe hlt0
  obtain ⟨hd1_live, _⟩ := ClassImage.at_index (d := Q) ord_qe hlt1
  have hF0 := imaginaryGenus_principalCoset_modFourTag_one hd disc hd0_live hd0_lab
  have hF1 := imaginaryGenus_decode_one_modFourTag_three hd disc
  exact ⟨⟨Q.decode zero, hd0_live, ipra_fact [hF0] => hF0.eqSymm, of_derivation .nil (.eqRefl _)⟩,
         ⟨Q.decode one, hd1_live, ipra_fact [hF1] => hF1.eqSymm, of_derivation .nil (.eqRefl _)⟩⟩

end FullTwoWayGenusDichotomy

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
