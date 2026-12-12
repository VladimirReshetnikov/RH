import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLevel

/-! Use the computed count of admissible bases in the level test.
The global size in the basis test is exactly this count. No
separate correlation inequality is required. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support)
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

def Counts.withTally (c : Counts) (A L X : PTm 2) : Counts :=
  { c with size := tally A L X }

theorem reflexive (A L X : PTm 2) (V D w : PTm n) :
    Γ ⊢[PRAAx] majors A L X (tally A L X) V D w (pairT V w) := by
  unfold majors
  ipra_enter [hi]
  exact le_refl _

theorem level_of_tally (c : Counts) (A L X Y Q T R t : PTm 2) (p r k s H z P b d u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (hH : Γ ⊢[PRAAx] le one H) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    let V := support p r k s
    let D := pred p * H
    let w := data p N s z
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] phaseTrace (character T) Y conjugate R t G G p (parameters p N s) y) →
    (Γ ⊢[PRAAx] restrictions A L X Y Q p N s V H z y) →
    (Γ ⊢[PRAAx] complete A L X V G D w) →
    (Γ ⊢[PRAAx] (c.withTally A L X).tests p r k s D (pairT V w)) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G K x y V D w ortho central diag trace terms vanish count
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p N := .andI hp (.andI hn prime)
  have hd := Common.one_le_mul _ _ (SpreadClassMass.pred_pos hp) hH
  have bound := correlation_price A L X Y Q (tally A L X) p N s V H z y (pairT V w)
    f terms vanish (reflexive _ _ _ _ _ _)
  exact level_tests (c.withTally A L X) T Y R t p r k s D (pairT V w) P b d u
    hp prime hs hd count ortho central diag trace bound

#print axioms level_of_tally

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
