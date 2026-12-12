import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainCoverage

/-! For the normalized character, the matrix row tests replace
the counts in the split level estimate. The projection and the
identification with the original phase are still required. -/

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
open SpreadClassMass.Lines (phaseTrace)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem level_of_chain (c : ChainList.Charts) (T R t : PTm 2) (p r k s P b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let u := blockPayload p r k s (chainForm p r k s)
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] phaseTrace (character T) (extension blockDigits blockReader) conjugate R t G G p
      (parameters p N s) y) →
    (Γ ⊢[PRAAx] c.tests p r k s (pred p * dualLength p r k s)) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G u K x y ortho central diag phase check
  exact level_of_blocks c.install.counts T R t p r k s (chainForm p r k s) P b d prime hs
    ortho central diag phase (c.counts _ _ _ _ _ prime check)

#print axioms level_of_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
