import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabeledFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorDivisibility

/-! # Two labels for complementary projectors

For a projector A modulo q, store short vectors for qI + A² and
qI + (I − A)². The reader uses the second label. The first label
is recovered by combining the reader with the stored unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBlockRank (regular_comm)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_identity)
open RationalIntegralRepresentation (primeIndex)
open RationalLocalModuleLength (peDivRect_congr_matEq)
open RationalMatrixAlgebra (identityMat)
open RationalResidueProjector
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_id)

structure ProjectorAt (M : PRAModel) (x : M.V) (q E e m A : PTm 1) : Prop where
  reg : inRegAlg E e m A ∈ theory M x
  integral : integerRect A m m ∈ theory M x
  proj : projects q A m ∈ theory M x

variable {n : ℕ}

def projectorLabel (f : PTm 2) (q E m C A y : PTm n) :=
  inst2 f (localRow q E m C (shiftedSquare q A m)) y

def reader (f : PTm 2) (q E m C A y : PTm n) :=
  projectorLabel f q E m C (complement A m) y

ipra_subst projectorLabel [subst_inst2,subst_localRow,subst_shiftedSquare]
ipra_subst reader [subst_projectorLabel,subst_complement]

variable {M : PRAModel} {x : M.V} {q E e m C d y A : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem ReductionAt.identity_projector (h : ReductionAt M x E e m C d)
    (hq : prime q ∈ theory M x) : ProjectorAt M x q E e m (identityMat m) where
  reg := by ipra_derive [field := h.field]; exact inRegAlg_id E e m field.andE₁.andE₁
  integral := by ipra_derive []; exact integer_identity m
  proj := by ipra_derive [hq]; exact projects_identity m hq

theorem ProjectorAt.weights (a : ProjectorAt M x q E e m A) (hq : prime q ∈ theory M x) :
    let B := shiftedSquare q A m
    let D := shiftedSquare q (complement A m) m
    (le one (weight B m) ⋏ le one (weight D m) ⋏
      primeIndex q B m * primeIndex q D m ≐ pw q m) ∈ theory M x := by
  ipra_derive [hq,ia := a.integral,proj := a.proj]
  exact pair_weight hq ia proj

theorem PairLabels.projector_factor (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (a : ProjectorAt M x q E e m A) :
    let B := shiftedSquare q A m
    LabeledFactor M x q E e m T B (primeIndex q B m) (projectorLabel f q E m C A y) := by
  refine labels.local_factor h hq large ?_ ?_ (a.weights hq).1
  · ipra_derive [field := h.field,reg := a.reg]
    exact shiftedSquare_regular q field.andE₁.andE₁ reg
  · ipra_derive [ia := a.integral]
    exact shiftedSquare_integer q ia

theorem PairLabels.reader_factor (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (a : ProjectorAt M x q E e m A) :
    let D := shiftedSquare q (complement A m) m
    LabeledFactor M x q E e m T D (primeIndex q D m) (reader f q E m C A y) := by
  refine labels.local_factor h hq large ?_ ?_ (a.weights hq).2.1
  · ipra_derive [field := h.field,reg := a.reg]
    have alg := field.andE₁.andE₁
    exact shiftedSquare_regular q alg (complement_regular alg reg)
  · ipra_derive [ia := a.integral]
    exact shiftedSquare_integer q (complement_integer ia)

theorem PairLabels.projector_label (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (a : ProjectorAt M x q E e m A) :
    let o := inst2 f (store m C one e) y
    (projectorLabel f q E m C A y ≐ inst3 g o (reader f q E m C A y) y) ∈ theory M x := by
  refine labels.factor_product h hq (labels.identity_factor q h)
    (labels.reader_factor h hq large a) (labels.projector_factor h hq large a) ?_ ?_
  · have parts : (primeIndex q (shiftedSquare q A m) m *
        primeIndex q (shiftedSquare q (complement A m) m) m ≐ pw q m) ∈ theory M x :=
      (a.weights hq).2.2
    ipra_derive [parts]
    exact (congrMul (one_mul _) (.eqRefl _)).eqTrans ((mul_comm _ _).eqTrans parts)
  · ipra_derive [hq,field := h.field,reg := a.reg,ia := a.integral,proj := a.proj]
    have alg := field.andE₁.andE₁
    have comm := regular_comm field.andE₁ (shiftedSquare_regular q alg (complement_regular alg reg))
      (shiftedSquare_regular q alg reg)
    exact orthogonal_insert_left hq (peDivRect_congr_matEq hq comm (pair_divisible hq ia proj))

#print axioms subst_projectorLabel
#print axioms subst_reader
#print axioms ReductionAt.identity_projector
#print axioms ProjectorAt.weights
#print axioms PairLabels.projector_factor
#print axioms PairLabels.reader_factor
#print axioms PairLabels.projector_label

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
