import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorLabels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTerminalWeight

/-! # Reading a principal endpoint

The weight of a generator and the prime part of the complementary
shifted square account for the entire prime power. Inserting the
identity as the middle factor therefore gives the stored unit label.
The identity projector takes J = I and K = qI. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (positive_factors)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (primeIndex)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul identityMat matMul_id_left)
open RationalResidueProjector (orthogonal complement complement_integer shiftedSquare terminal_weight
  shifted_divisible orthogonal_insert_right orthogonal_prime_identity orthogonal_complement_identity)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_scale)

variable {M : PRAModel} {x : M.V} {q E e m C d y U J K : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.reader_terminal (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (u : ProjectorAt M x q E e m U)
    (rj : inRegAlg E e m J ∈ theory M x) (rk : inRegAlg E e m K ∈ theory M x)
    (ij : integerRect J m m ∈ theory M x) (ik : integerRect K m m ∈ theory M x)
    (fac : matEq (matMul J K m m m) (scaleMat (natCode q) (identityMat m) m m) m m ∈ theory M x)
    (ku : orthogonal q K U m ∈ theory M x) (jw : orthogonal q J (complement U m) m ∈ theory M x) :
    (reader f q E m C U y ≐ inst2 f (store m C one e) y) ∈ theory M x := by
  let B := shiftedSquare q (complement U m) m
  have wt : (weight J m * primeIndex q B m ≐ pw q m) ∈ theory M x := by
    ipra_derive [hq,field := h.field,rk,ru := u.reg,ij,ik,iu := u.integral,proj := u.proj,fac,ku,jw]
    exact terminal_weight hq field.andE₁ rk ru ij ik iu proj fac ku jw
  have live : le one (weight J m) ∈ theory M x := by
    ipra_derive [hq,wt]
    have pos := pw_one_le (le_trans Common.one_le_two hq.andE₁) m
    exact (positive_factors (le_congr (.eqRefl one) wt.eqSymm pos)).andE₁
  have parts : (weight J m * one * primeIndex q B m ≐ pw q m) ∈ theory M x := by
    ipra_derive [wt]
    exact (congrMul (Common.mul_one_right _) (.eqRefl _)).eqTrans wt
  have div : orthogonal q (matMul J (identityMat m) m m m) B m ∈ theory M x := by
    ipra_derive [hq,ij,iu := u.integral,jw]
    exact orthogonal_insert_right hq (shifted_divisible hq ij (complement_integer iu) jw)
  have eq := labels.factor_product h hq (labels.generator_factor q h rj ij live)
    (labels.identity_factor q h) (labels.reader_factor h hq large u) parts div
  ipra_derive [eq,diag := labels.stored_unit_diagonal h]
  exact eq.eqTrans diag

theorem PairLabels.reader_identity (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) :
    (reader f q E m C (identityMat m) y ≐ inst2 f (store m C one e) y) ∈ theory M x := by
  let K := scaleMat (natCode q) (identityMat m) m m
  have u := h.identity_projector hq
  refine labels.reader_terminal (K := K) h hq large u u.reg ?_ u.integral ?_ ?_ ?_ ?_
  · ipra_derive [reg := u.reg]
    exact inRegAlg_scale (natCode q) reg
  · ipra_derive [ii := u.integral]
    exact integer_scale q ii
  · ipra_derive []
    exact matMul_id_left K m m
  · ipra_derive [hq]
    exact orthogonal_prime_identity m hq
  · ipra_derive [hq]
    exact orthogonal_complement_identity (identityMat m) m hq

#print axioms PairLabels.reader_terminal
#print axioms PairLabels.reader_identity

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
