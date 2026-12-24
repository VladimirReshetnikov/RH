import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBoundedRelation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairLabels

/-! # Reading the residual factor of a short vector

The table entry is computed from the matrix and the prime.
Its label and its norm relation refer to exactly the same column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (primeIndex subst_primeIndex norm subst_norm normRelation
  bounded_relation)
open RationalShortMultiple (vector coefficient subst_vector)
open RationalStarAlgebraTraceForm (inRegAlg)

def localRow {n : ℕ} (q E m C L : PTm n) :=
  let t := primeIndex q L m
  let W := vector L m t
  store m C (quo (norm E m W) t) W

ipra_subst localRow [subst_store,quo,subst_ap2,subst_norm,subst_vector,subst_primeIndex]

variable {M : PRAModel} {x : M.V} {q E e m C d y L : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem PairLabels.local_row (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (hq : prime q ∈ theory M x)
    (large : lt C q ∈ theory M x) (reg : inRegAlg E e m L ∈ theory M x)
    (il : integerRect L m m ∈ theory M x) (live : le one (weight L m) ∈ theory M x) :
    let t := primeIndex q L m
    let W := vector L m t
    let s := quo (norm E m W) t
    normRelation q E e m L (coefficient L m t) W t s (quo (weight L m) t) ∈ theory M x ∧
      T s W (inst2 f (localRow q E m C L) y) := by
  intro t W s
  have sol : (normRelation q E e m L (coefficient L m t) W t s (quo (weight L m) t) ⋏
      good s (norm E m W) ⋏ le s C) ∈ theory M x := by
    ipra_derive [field := h.field,base := h.base,hm := h.pos,cap := h.entries,small := h.room,
      hq,large,reg,il,live]
    exact bounded_relation field base hm cap small hq large reg il live
  exact ⟨sol.1,(labels.stored (X := W) (t := s) h sol.1.2.2.1 sol.2.1 sol.2.2).2⟩

#print axioms subst_localRow
#print axioms PairLabels.local_row

end LeanProofs.IPRA.Analysis.RationalBoundedInputs
