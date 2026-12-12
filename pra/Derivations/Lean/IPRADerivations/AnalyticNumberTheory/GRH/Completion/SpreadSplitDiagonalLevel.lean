import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalTests

/-! The normalized split level from the original character.
All scalar conjugations and their trace identities follow
from a single trace rule for each group element. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadClassPairing (coeff character fixed)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_trace (T Z : PTm 2) (p r k s P b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let u := normalizedInput p r k s
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] Phase.tableLaw Z p y) →
    (Γ ⊢[PRAAx] Dilation.raw (character T) Z p r k s y) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G u K x y ortho central diag law h
  exact level_of_samples T Dilation.selector Z p r k s P b d prime hs ortho central diag
    (Dilation.tests _ _ _ _ _ _ _ prime law h)

#print axioms level_of_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
