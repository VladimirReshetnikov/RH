import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Core.BinderTactics

/-!
# Checking a prime-integral rational determinant and inverse

A rational code passes the local entry test when its actual denominator
is prime to the chosen prime. The normalized additions and products in
the original determinant program preserve this test, also for zero
entries. An integral inverse then proves that the two actual nonzero
determinants have signed valuation zero.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalIntegerNormalization (normalize normalize_denominator normalize_unit_denominator
  reduced_denominator_identity divisor integerCode normalize_preserves_value)
open RationalArithmetic (add multiply negative productDenominator product_denominator_positive)
open RationalGaussianEmbedding (scalarOne embed_eq_iff embed_multiply embed_one)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding product product_zero
  product_succ subst_product signedBody signed_body_at rawProduct sign sign_even sign_odd)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual factorBody factorData factor_body_at)
open GaussianScalarIdentityDeterminant (identityTable identity_det_of_values)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit_bound parity_cases)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_dvd' lpf_prime')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_unique not_dvd_one val_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integral (p x : PTm n) : Fm PTm n := neg (dvd p (denominatorOf x))
ipra_subst integral [dvd]

private theorem integral_congr (p : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p x := by
  have den : Γ ⊢[PRAAx] denominatorOf x ≐ denominatorOf y := by
    ipra_congr (denominatorOf (var 0) : PTm 1) with [h]
  exact .impI (.impE hy.wk (dvd_congr den.wk Prf.hyp0))

theorem integral_normalize (p D : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] neg (dvd p D)) :
    Γ ⊢[PRAAx] integral p (normalize a D) :=
  .impI (.impE h.wk (dvd_congr ((mul_comm _ _).eqTrans (reduced_denominator_identity a D hd).wk.eqSymm)
    (dvd_mul' (Common.pos_of_two_le hp.andE₁).wk (divisor a D) (dvd_congr (normalize_denominator a D hd).wk Prf.hyp0))))

private theorem product_den_unit (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] neg (dvd p (productDenominator x y)) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hx.wk.wk Prf.hyp0) (.impE hy.wk.wk Prf.hyp0))

theorem integral_add (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p (add x y) :=
  integral_normalize p _ _ hp (product_denominator_positive x y) (product_den_unit p x y hp hx hy)

theorem integral_multiply (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] integral p (multiply x y) :=
  integral_normalize p _ _ hp (product_denominator_positive x y) (product_den_unit p x y hp hx hy)

theorem integral_negative (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] integral p (negative x) :=
  integral_normalize p _ _ hp (denominator_positive x) hx

private theorem integral_of_den_one (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) : Γ ⊢[PRAAx] integral p x :=
  .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr h.wk Prf.hyp0))

private theorem integral_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] integral p scalarOne :=
  integral_of_den_one p _ hp (normalize_unit_denominator (ZT.ofNat one))

def integralTerms (body : PTm 2) (p x N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ integral (Syn.shift p) (inst2 body (var 0) (Syn.shift x)))
ipra_subst integralTerms [subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem integral_at (body : PTm 2) (p x N i : PTm n) (h : Γ ⊢[PRAAx] integralTerms body p x N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] integral p (inst2 body i x) :=
  .impE (by ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integral,subst_inst2] using h.allE i) hi

private theorem prefix_integral (body fold : PTm 2) (p x N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integralTerms body p x N)
    (h0 : Γ ⊢[PRAAx] integral p (inst2 fold zero x))
    (step : ∀ {j : ℕ} {Δ : List (Fm PTm j)} (p x i : PTm j), (Δ ⊢[PRAAx] prime p) →
      (Δ ⊢[PRAAx] integral p (inst2 fold i x)) → (Δ ⊢[PRAAx] integral p (inst2 body i x)) →
      (Δ ⊢[PRAAx] integral p (inst2 fold (succ i) x))) :
    Γ ⊢[PRAAx] integral p (inst2 fold N x) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (inst2 fold (var 0) (Syn.shift x))) := by
    ipra_qfind (⟨le_QF _ _,by simp [integral,dvd,neg,Fm.QF]⟩) [subst_le,subst_integral,subst_inst2]
    · exact .impI h0.wk
    · refine .impI ?_
      let s : PTm n → PTm (n+1) := Syn.shift; let i : PTm (n+1) := var 0
      let Δ := le (succ i) (s N) :: (le i (s N) ⟶ integral (s p) (inst2 fold i (s x))) :: Γ.map Fm.shift
      exact step (s p) (s x) i
        (by simpa only [Δ,s,Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk.wk)
        (.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_trans (le_succ_self i) Prf.hyp0))
        (integral_at body (s p) (s x) (s N) i
          (by simpa only [Δ,s,Fm.shift,subst_integralTerms,Syn.shift] using h.shift.wk.wk) Prf.hyp0)
  exact .impE (by ipra_simpa_inst [Fm.subst_imp,subst_le,subst_integral,subst_inst2] using all.allE N) (le_refl N)

theorem integral_product (body : PTm 2) (p x N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTerms body p x N) : Γ ⊢[PRAAx] integral p (product body N x) := by
  let fold : PTm 2 := product body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = product body i x := by
    simp only [fold,inst2,subst_product,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa only [atI] using prefix_integral body fold p x N hp h
    (by rw [atI]; exact integral_congr p (product_zero _ _) (integral_one p hp))
    (fun q y i hq hi hy => by rw [atI] at hi ⊢; exact integral_congr q (product_succ body i y) (integral_multiply q _ _ hq hi hy))

theorem integral_sum (body : PTm 2) (p x N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTerms body p x N) : Γ ⊢[PRAAx] integral p (RationalFiniteSum.sum body N x) := by
  let fold : PTm 2 := RationalFiniteSum.sum body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = RationalFiniteSum.sum body i x := by
    simp only [fold,inst2,RationalFiniteSum.subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa only [atI] using prefix_integral body fold p x N hp h
    (by rw [atI]; exact integral_congr p (RationalFiniteSum.sum_zero _ _) (integral_of_den_one p _ hp (congrSucc (snd_pair _ _))))
    (fun q y i hq hi hy => by rw [atI] at hi ⊢; exact integral_congr q (RationalFiniteSum.sum_succ body i y) (integral_add q _ _ hq hi hy))

def integralRow (p A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))
def integralMatrix (p A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integralRow (Syn.shift p) (Syn.shift A) (Syn.shift m) (var 0))
ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst integralMatrix [Syn.subst_shift,Syn.shift_subst]

private theorem integral_cell (p A m i j : PTm n) (h : Γ ⊢[PRAAx] integralMatrix p A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] integral p (cell A i j) :=
  .impE (by ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integral,subst_cell] using
    (Prf.impE (show Γ ⊢[PRAAx] lt i m ⟶ integralRow p A m i by
      ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integralRow] using h.allE i) hi).allE j) hj

private theorem integral_sign (p m w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (sign m w) :=
  .orE (parity_cases m w)
    (integral_congr p (sign_even m w Prf.hyp0) (integral_one p hp.wk))
    (integral_congr p (sign_odd m w Prf.hyp0) (integral_negative p scalarOne hp.wk (integral_one p hp.wk)))

private theorem integral_word_product (p A m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p A m) : Γ ⊢[PRAAx] integral p (rawProduct A m w) := by
  apply integral_product factorBody p (factorData A m w) m hp
  ipra_enter [hj] with [h' := h] using [subst_integralMatrix]
  let s : PTm n → PTm (n+1) := Syn.shift; let j : PTm (n+1) := var 0
  simpa only [s,j,Syn.shift,GaussianScalarDeterminant.subst_factorData] using
    integral_congr (s p) (factor_body_at (s A) (s m) (s w) j)
      (integral_cell (s p) (s A) (s m) _ _ h' (digit_bound (s m) (s w) j hj) hj)

/-- Every term in the actual retained determinant scan has prime-unit
denominator, so the determinant has one as well, including at zero. -/
theorem determinant_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p A m) : Γ ⊢[PRAAx] integral p (determinant A m) := by
  apply integral_sum signedBody p (pairT A m) (count m) hp
  ipra_enter [hin] with [hp' := hp, h' := h] using [AnalyticNumberTheory.Fermat.subst_prime,
    subst_integralMatrix]
  let s : PTm n → PTm (n+1) := Syn.shift; let j : PTm (n+1) := var 0
  let w := GaussianPolynomialDeterminant.wordCode (s m) j
  simpa only [s,j,Syn.shift,subst_pairT,RationalFiniteSum.term] using
    integral_congr (s p) (signed_body_at (s A) (s m) j)
      (integral_multiply (s p) _ _ hp' (integral_sign (s p) (s m) w hp') (integral_word_product (s p) (s A) (s m) w hp' h'))

/-- The decoded denominator of each matrix entry is one. -/
def integerRow (A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ (denominatorOf (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐ one))

def integerMatrix (A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integerRow (Syn.shift A) (Syn.shift m) (var 0))

ipra_subst integerRow [Syn.subst_shift, Syn.shift_subst, one]
ipra_subst integerMatrix [Syn.subst_shift, Syn.shift_subst]

private theorem integral_of_integer_matrix (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integerMatrix A m) : Γ ⊢[PRAAx] integralMatrix p A m := by
  unfold integralMatrix integralRow
  ipra_enter [hi, hj] with [hp, h] using [subst_integral, subst_integerMatrix, AnalyticNumberTheory.Fermat.subst_prime]
  let s2 (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (s2 m) :: lt (var 1) (s2 m) :: Γ.map (Fm.shift ∘ Fm.shift)
  change Δ ⊢[PRAAx] integerMatrix (s2 A) (s2 m) at h
  change Δ ⊢[PRAAx] lt (var 1) (s2 m) at hi; change Δ ⊢[PRAAx] lt (var 0) (s2 m) at hj
  have row : Δ ⊢[PRAAx] integerRow (s2 A) (s2 m) (var 1) := by
    ipra_elim h at (var 1) with [hi] using [integerMatrix, subst_integerRow]
  have denom : Δ ⊢[PRAAx] denominatorOf (cell (s2 A) (var 1) (var 0)) ≐ one := by
    ipra_elim row at (var 0) with [hj] using [integerRow, subst_cell, RationalSupMetric.subst_denominatorOf, one]
  exact integral_of_den_one (s2 p) _ hp denom

/-- The actual scalar determinant of an integer matrix is integral.
Any larger denominator would have a least prime factor, contradicting
the existing prime-integrality result at that prime. -/
theorem determinant_denominator_one (A m : PTm n) (h : Γ ⊢[PRAAx] integerMatrix A m) :
    Γ ⊢[PRAAx] denominatorOf (determinant A m) ≐ one := by
  refine .orE (lt_or_le one (denominatorOf (determinant A m))) ?_ (le_antisymm Prf.hyp0 (denominator_positive _))
  ipra_branch large with [h]
  have prime := lpf_prime' large
  exact .botE _ (.impE (determinant_integral _ A m prime (integral_of_integer_matrix _ A m prime h)) (lpf_dvd' large))

theorem denominator_valuation_zero (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] val p (denominatorOf x) ≐ zero :=
  val_unique hp.andE₁ (Common.pos_of_one_le (denominator_positive x))
    ((one_mul _).eqSymm.eqTrans (congrMul (pw_zero p).eqSymm (.eqRefl _))) h

private def onAxis (A m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix A m m

def inverseAgreement (A B m : PTm n) : Fm PTm n :=
  scalarCellsEqual (matrixProduct (onAxis A m) (onAxis B m) m) (identityTable m) m

private theorem unit_of_nonnegative_product (p x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y)
    (nx : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero x) (ny : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero y)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalEq (multiply x y) scalarOne) :
    Γ ⊢[PRAAx] ZT.eq (RationalPrimeValuation.value p x) (ZT.ofNat zero) := by
  have oneVal := RationalPrimeValuation.value_of_representation p scalarOne one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl one)
    (normalize_preserves_value _ _ (le_refl one))
  have eq := (ZT.toZ_eq (RationalPrimeValuation.value_multiply p x y hp nx ny).andE₂).symm.trans
    ((ZT.toZ_eq (RationalPrimeValuation.congr_value p (multiply x y) scalarOne hp oneVal.andE₁ h).andE₂).trans
      (ZT.toZ_eq oneVal.andE₂))
  have dx := denominator_valuation_zero p x hp hx
  have dy := denominator_valuation_zero p y hp hy
  have nxny : Γ ⊢[PRAAx] val p (zabs (numeratorOf x)) + val p (zabs (numeratorOf y)) ≐ zero := by
    apply deriveNat
    rw [ZT.toZ_add] at eq
    simp only [RationalPrimeValuation.value, ZT.toZ, Q.mk_add, map_add] at eq ⊢
    rw [natEq dx, natEq dy, natEq ((AnalyticNumberTheory.ValuationMul.val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)),
      natEq (val_one hp.andE₁)] at eq
    simpa only [Q.mk_zero, map_zero, _root_.sub_zero, sub_self] using eq
  change Γ ⊢[PRAAx] val p (zabs (numeratorOf x)) + zero ≐ zero + val p (denominatorOf x)
  exact (add_zero _).eqTrans ((le_antisymm (le_congr (.eqRefl _) nxny (le_add_right _ _)) (zero_le _)).eqTrans
    ((zero_add zero).eqSymm.eqTrans (congrAdd (.eqRefl zero) dx.eqSymm)))

/-- Inverting the presented matrix with prime-integral entries certifies
its actual rational determinant as a unit at that prime. -/
theorem determinant_unit_of_integral_inverse (p A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralMatrix p A m)
    (hb : Γ ⊢[PRAAx] integralMatrix p B m) (h : Γ ⊢[PRAAx] inverseAgreement A B m) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant A m) ⋏
      ZT.eq (RationalPrimeValuation.value p (determinant A m)) (ZT.ofNat zero) := by
  let da := scalarDet (onAxis A m) m; let db := scalarDet (onAxis B m) m
  have prod : Γ ⊢[PRAAx] qmul da db ≐ GaussianRationalSyntheticDivision.qone :=
    (GaussianScalarDeterminantMultiplication.scalar_det_multiply (onAxis A m) (onAxis B m) m).eqSymm.eqTrans
      (identity_det_of_values _ _ h)
  have an := RationalDeterminantPrimeProduct.determinant_numerator_positive A m
    (.impI (.impE GaussianRationalCurveFibers.gaussian_one_nonzero
      (prod.wk.eqSymm.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl db)).eqTrans (qmul_zero_left db)))))
  exact .andI an (unit_of_nonnegative_product p _ _ hp (determinant_integral p A m hp ha)
    (determinant_integral p B m hp hb) an
    (RationalDeterminantPrimeProduct.determinant_numerator_positive B m
      (.impI (.impE GaussianRationalCurveFibers.gaussian_one_nonzero
        (prod.wk.eqSymm.eqTrans ((qmul_congr (.eqRefl da) Prf.hyp0).eqTrans (qmul_zero_right da))))))
    ((embed_eq_iff (multiply (determinant A m) (determinant B m)) scalarOne).iffMp
      ((embed_multiply _ _).eqTrans ((qmul_congr (determinant_embedding A m) (determinant_embedding B m)).eqTrans
        (prod.eqTrans embed_one.eqSymm)))))

theorem determinant_unit_of_integral_inverse_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (prime (var 0) ⟶ integralMatrix (var 0) (var 1) (var 3) ⟶ integralMatrix (var 0) (var 2) (var 3) ⟶
        inverseAgreement (var 1) (var 2) (var 3) ⟶
        RationalPrimeValuation.nonzero (determinant (var 1) (var 3)) ⋏
          ZT.eq (RationalPrimeValuation.value (var 0) (determinant (var 1) (var 3))) (ZT.ofNat zero)) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (determinant_unit_of_integral_inverse _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
