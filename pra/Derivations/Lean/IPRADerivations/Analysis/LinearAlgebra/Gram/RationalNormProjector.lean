import IPRADerivations.Core.Conjunction
import IPRADerivations.Algebra.QuadraticPrimitive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConjugatePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticScalarGrid
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueProjector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Splitting conjugate factors of a norm at primes dividing it

For A = π and B = π̄ let u invert the trace modulo the norm k.
Then uB selects the rows on which π vanishes, and uA selects the
conjugate rows. The same signed scalar works at every prime of k. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalNormRows

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalAlgebra (add_congr multiply_commutative)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalCoprimeResidue (prime_multiple)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integral_of_integer
  rectTests integer_of_rectTests)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open RationalKroneckerProduct (matKron_add_right matKron_congr_matEq matKron_scale_right matKron_id)
open RationalLocalModuleLength (peDivRect peDivRect_congr_matEq)
open RationalLocalTiltingDescent (peDivRect_scale_integral)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right scaleMat_scaleMat scaleMat_one integralRect_scaleMat)
open RationalMatrixValuation (modAt eqAt transAt symmAt rightAt divisibleAt of_equal
  bound_of_divisible sub_of_sum sum_bound neg_bound fixesRows principal_right)
open RationalNaturalScaling (scalar_add)
open RationalQuadratic (normAction normAction_add normAction_congr scalar_normAction)
open RationalResidueProjector (orthogonal projects complement)
open RationalSignedInteger (natCode normalize_one_congr normalize_one_mul normalize_one_add)
open RationalStarAlgebraTraceForm (blockMetric inRegAlg_scale)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private integral_of_den_one from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B h k s E a C L r : PTm n} {t u err : ZT n}

/-- Use the inverse of the imaginary coefficient of π² supplied by
`QuadraticPrimitive.square_inverse`. Only precision k is needed. -/
theorem trace_inverse (c b : ZT n) (π : QT n)
    (sq : Γ ⊢[PRAAx] inverse (QT.mul c b π π).im (k*k) u err) :
    Γ ⊢[PRAAx] inverse (trace b π) k (π.im*u) (ZT.ofNat k*err) := by
  unfold inverse at sq ⊢
  ipra_zlc [QT.mul,trace] sq

theorem quadratic_trace (c b : ZT n) (π : QT n) :
    Γ ⊢[PRAAx] matEq (matAdd (normAction c b π) (normAction c b (QT.conj b π)) two two)
      (scaleMat (normalize (trace b π) one) (identityMat two) two two) two two := by
  have e : Γ ⊢[PRAAx] QT.eqFm (QT.add π (QT.conj b π)) ⟨trace b π,ZT.ofNat zero⟩ := by
    refine .andI ?_ ?_ <;> ipra_lc [QT.add,QT.conj,trace]
  exact ipra_chain matEq_trans [normAction_add _ _ _ _,
    matEq_of_eq (normAction_congr c b e),matEq_symm (scalar_normAction c b _)]

theorem repeat_trace (U : PTm n)
    (tr : Γ ⊢[PRAAx] matEq (matAdd A B h h) (scaleMat s (identityMat h) h h) h h) :
    Γ ⊢[PRAAx] matEq (matAdd (blockMetric A U h) (blockMetric B U h) (U*h) (U*h))
      (scaleMat s (identityMat (U*h)) (U*h) (U*h)) (U*h) (U*h) :=
  ipra_chain matEq_trans [
    matEq_symm (matKron_add_right (identityMat U) A B U U h h),
    matKron_congr_matEq (matEq_refl _ _ _) tr,
    matKron_scale_right s (identityMat U) (identityMat h) U U h h,
    scaleMat_congr_matEq (rationalEq_refl _) (matKron_id U h)]

theorem signed_scale (ds : Γ ⊢[PRAAx] denominatorOf s ≐ one)
    (ia : Γ ⊢[PRAAx] integerRect A h r) :
    Γ ⊢[PRAAx] integerRect (scaleMat s A h r) h r := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ds,ia] using [rectTests,subst_prime,subst_scaleMat,
    subst_denominatorOf,subst_integralRect,subst_integerRect]
  exact integralRect_scaleMat _ _ _ _ _ hp (integral_of_den_one _ _ hp ds) (integral_of_integer hp ia)

theorem conjugate_scale (s : PTm n) (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B) :
    Γ ⊢[PRAAx] conjugatePair E a C h (scaleMat s A h h) (scaleMat s B h h) := by
  refine .andI (inRegAlg_scale s cg.andE₁) (.andI (inRegAlg_scale s cg.andE₂.andE₁) ?_)
  exact ipra_chain matEq_trans [scaleMat_mul_left s C A h h h,
    scaleMat_congr_matEq (rationalEq_refl s) cg.andE₂.andE₂,
    matEq_symm (scaleMat_mul_right s B C h h h)]

theorem projector_sum (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p k)
    (tr : Γ ⊢[PRAAx] matEq (matAdd A B h h)
      (scaleMat (normalize t one) (identityMat h) h h) h h)
    (inv : Γ ⊢[PRAAx] inverse t k u err) :
    let z := normalize u one
    Γ ⊢[PRAAx] modAt p one (matAdd (scaleMat z A h h) (scaleMat z B h h) h h)
      (identityMat h) h h := by
  intro z
  let I := identityMat h
  let w := normalize err one
  have e : Γ ⊢[PRAAx] add (natCode one) (multiply (natCode k) w) ≐
      multiply z (normalize t one) :=
    (add_congr (.eqRefl _) (normalize_one_mul (ZT.ofNat k) err)).eqTrans
      ((normalize_one_add (ZT.ofNat one) _).eqTrans ((normalize_one_congr (ZT.eq_symm inv)).eqTrans
        ((normalize_one_mul t u).eqSymm.eqTrans (multiply_commutative _ _))))
  have errI := signed_scale (normalize_unit_denominator err) (integer_identity (Γ := Γ) h)
  refine of_equal hp (sub_of_sum ?_) (bound_of_divisible hp (prime_multiple hp div errI))
  exact ipra_chain matEq_trans [
    matAdd_comm _ _ _ _,
    matAdd_congr_matEq (matEq_symm (scaleMat_one I h h)) (scaleMat_scaleMat (natCode k) w I h h),
    scalar_add _ _ I h h,
    scaleMat_congr_matEq (rationalEq_of_eq e) (matEq_refl I h h),
    matEq_symm (scaleMat_scaleMat z (normalize t one) I h h),
    scaleMat_congr_matEq (rationalEq_refl z) (matEq_symm tr),
    scaleMat_add z A B h h]

theorem factor_kills (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p k)
    (ab : Γ ⊢[PRAAx] factor A B h k) :
    Γ ⊢[PRAAx] orthogonal p A B h :=
  peDivRect_congr_matEq hp ab (prime_multiple hp div (integer_identity h))

theorem scale_orthogonal (hp : Γ ⊢[PRAAx] prime p) (ds : Γ ⊢[PRAAx] denominatorOf s ≐ one)
    (ab : Γ ⊢[PRAAx] orthogonal p A B h) :
    Γ ⊢[PRAAx] orthogonal p (scaleMat s A h h) (scaleMat s B h h) h := by
  have hs := integral_of_den_one _ _ hp ds
  refine peDivRect_congr_matEq hp ?_ (peDivRect_scale_integral hp hs
    (peDivRect_scale_integral hp hs ab))
  exact matEq_trans (scaleMat_mul_right s A _ h h h)
    (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_left s A B h h h))

theorem projects_of_sum (hp : Γ ⊢[PRAAx] prime p) (ib : Γ ⊢[PRAAx] integralRect p B h h)
    (tot : Γ ⊢[PRAAx] modAt p one (matAdd A B h h) (identityMat h) h h)
    (ab : Γ ⊢[PRAAx] orthogonal p A B h) :
    Γ ⊢[PRAAx] projects p B h := by
  have e : Γ ⊢[PRAAx] modAt p one (complement B h) A h h := by
    refine of_equal hp ?_ (symmAt hp tot)
    unfold complement
    ipra_mat_expr
  exact divisibleAt hp (rightAt hp e ib) ab

theorem projector_pair (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p k)
    (ab : Γ ⊢[PRAAx] pair A B h k) (cg : Γ ⊢[PRAAx] conjugatePair E a C h A B)
    (tr : Γ ⊢[PRAAx] matEq (matAdd A B h h)
      (scaleMat (normalize t one) (identityMat h) h h) h h)
    (inv : Γ ⊢[PRAAx] inverse t k u err) :
    let F := scaleMat (normalize u one) A h h
    let D := scaleMat (normalize u one) B h h
    Γ ⊢[PRAAx] integerRect F h h ⋏ integerRect D h h ⋏ conjugatePair E a C h F D ⋏
      modAt p one (matAdd F D h h) (identityMat h) h h ⋏
      projects p F h ⋏ projects p D h ⋏ orthogonal p F D h ⋏ orthogonal p D F h := by
  intro F D
  have ds := normalize_unit_denominator (Γ := Γ) u
  have iF := signed_scale ds ab.andE₁
  have iD := signed_scale ds ab.andE₂.andE₁
  have tot := projector_sum hp div tr inv
  have rev := transAt hp (eqAt hp (matAdd_comm D F h h)) tot
  have fd := scale_orthogonal hp ds (factor_kills hp div ab.andE₂.andE₂.andE₁)
  have df := scale_orthogonal hp ds (factor_kills hp div ab.andE₂.andE₂.andE₂)
  exact ipra_and [iF,iD,conjugate_scale _ cg,tot,
    projects_of_sum hp (integral_of_integer hp iF) rev df,
    projects_of_sum hp (integral_of_integer hp iD) tot fd,fd,df]

/-- Any array of rows killing π modulo p reads its conjugate projector as the
identity. In particular take L = π̄, the array in the norm divisibility test. -/
theorem projector_rows (hp : Γ ⊢[PRAAx] prime p) (ds : Γ ⊢[PRAAx] denominatorOf s ≐ one)
    (il : Γ ⊢[PRAAx] integralRect p L r h)
    (tot : Γ ⊢[PRAAx] modAt p one (matAdd (scaleMat s A h h) B h h) (identityMat h) h h)
    (kill : Γ ⊢[PRAAx] peDivRect p one (matMul L A r h h) r h) :
    Γ ⊢[PRAAx] fixesRows p one L r B h ⋏
      peDivRect p one (matMul L (scaleMat s A h h) r h h) r h := by
  have off := peDivRect_congr_matEq hp (scaleMat_mul_left s L A r h h)
    (peDivRect_scale_integral hp (integral_of_den_one _ _ hp ds) kill)
  refine .andI ?_ off
  refine of_equal hp ?_ (sum_bound hp (principal_right hp il tot)
    (neg_bound hp (bound_of_divisible hp off)))
  ipra_mat_expr

theorem projector_factor_rows (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p k)
    (ab : Γ ⊢[PRAAx] pair A B h k)
    (tr : Γ ⊢[PRAAx] matEq (matAdd A B h h)
      (scaleMat (normalize t one) (identityMat h) h h) h h)
    (inv : Γ ⊢[PRAAx] inverse t k u err) :
    let F := scaleMat (normalize u one) A h h
    let D := scaleMat (normalize u one) B h h
    Γ ⊢[PRAAx] fixesRows p one B h D h ⋏ orthogonal p B F h ⋏
      fixesRows p one A h F h ⋏ orthogonal p A D h := by
  intro F D
  have ds := normalize_unit_denominator (Γ := Γ) u
  have tot := projector_sum hp div tr inv
  have rev := transAt hp (eqAt hp (matAdd_comm D F h h)) tot
  have x := projector_rows hp ds (integral_of_integer hp ab.andE₂.andE₁) tot
    (factor_kills hp div ab.andE₂.andE₂.andE₂)
  have y := projector_rows hp ds (integral_of_integer hp ab.andE₁) rev
    (factor_kills hp div ab.andE₂.andE₂.andE₁)
  exact ipra_and [x.andE₁,x.andE₂,y.andE₁,y.andE₂]

#print axioms trace_inverse
#print axioms quadratic_trace
#print axioms repeat_trace
#print axioms signed_scale
#print axioms conjugate_scale
#print axioms projector_sum
#print axioms factor_kills
#print axioms scale_orthogonal
#print axioms projects_of_sum
#print axioms projector_pair
#print axioms projector_rows
#print axioms projector_factor_rows

end LeanProofs.IPRA.Analysis.RationalNormRows
