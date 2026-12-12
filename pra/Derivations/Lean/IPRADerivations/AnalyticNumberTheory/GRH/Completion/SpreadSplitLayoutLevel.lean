import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutCancellation

/-! Specialize the split level estimate to a layout of the required
size. Only the two finite address checks, Fourier inversion, the
projection and phase identities and the basis estimates remain. -/

set_option autoImplicit false
set_option maxHeartbeats 325000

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

theorem level_of_layout (c : Counts) (A : PTm 3) (E X T R t : PTm 2) (p r k s H B z P b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (hH : Γ ⊢[PRAAx] le one H) :
    let N := dimension r k
    let G := survivors p N s
    let m := upper r k*s
    let u := payload p N s m B z
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    let V := support p r k s
    let w := data p N s u
    (Γ ⊢[PRAAx] triangular A N s m z) →
    (Γ ⊢[PRAAx] addresses A E N s m z) →
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] phaseTrace (character T) (extension A E) conjugate R t G G p (parameters p N s) y) →
    (Γ ⊢[PRAAx] inversion X (extension A E) p N s H u y) →
    (Γ ⊢[PRAAx] (c.withTally (matrixCode A) (formCode A) X).tests p r k s (pred p * H) (pairT V w)) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G m u K x y V w shape loc ortho central diag phase inv count
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p N := .andI prime.andE₁ (.andI hn prime)
  refine level_of_tally c (matrixCode A) (formCode A) X (extension A E) (reverseIndex A E) T R t
    p r k s H u P b d u prime.andE₁ prime hs hH ortho central diag phase ?_
    (support_complete A X p r k s B z _ _ prime) count
  have e := layout_restrictions A E X p N s m B z H d f shape loc inv
  have size : Γ ⊢[PRAAx] pw p m ≐ V := (pw_pow p (upper r k) s).eqSymm
  ipra_rw [size] at e using [subst_restrictions]
  exact e

#print axioms level_of_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
