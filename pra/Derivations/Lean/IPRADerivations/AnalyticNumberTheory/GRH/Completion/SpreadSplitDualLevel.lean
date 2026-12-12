import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualInversion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutLevel

/-! Apply the Fourier calculation to the tally for one split level.
The only conditions on the dual layout concern its trace pairing
with the support and the support lookup. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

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

theorem level_of_dual (c : Counts) (A J : PTm 3) (E T R t : PTm 2) (p r k s q B z P b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let H := pw p q
    let X := dualCode J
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
    (Γ ⊢[PRAAx] perpendicular A J p N s m q z) →
    (Γ ⊢[PRAAx] detectsOutside A J E p N s m q z) →
    (Γ ⊢[PRAAx] (c.withTally (matrixCode A) (formCode A) X).tests p r k s (pred p * H) (pairT V w)) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro H X N G m u K x y V w shape loc ortho central diag phase perp test count
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p N := .andI prime.andE₁ (.andI hn prime)
  have hp := le_trans Common.one_le_two prime.andE₁
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos with [hp] using [H]
  exact level_of_layout c A E X T R t p r k s H B z P b d prime hs hH shape loc ortho central diag phase
    (dual_inversion A J E p N s m q B z d f perp test) count

#print axioms level_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
