import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitMean
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRationalLevel

/-! A single split level for the normalized character estimate.
The conjugations and group size come from the same tuple list
as the basis count. The projection, trace identification and
comparison of correlations with counts are separate inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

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
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadClassPairing (coeff character fixed meanEnergy)
open SpreadClassMass (torus_sample sample_energy price correlations)
open SpreadClassMass.Lines (phaseTrace)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient Level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitLevel (T : PTm 2) (p N s P u : PTm n) : Level n where
  matrices := T
  perm := forLevel conjugate
  inv := forLevel reverseConjugate
  size := survivors p N s
  group := survivors p N s
  projection := P
  input := input p N s u

theorem trace_energy (Y V R t : PTm 2) (p N s x d u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    let z := parameters p N s
    let y := pairT d (input p N s u)
    (Γ ⊢[PRAAx] phaseTrace Y V conjugate R t G G p z y) →
    (Γ ⊢[PRAAx] meanEnergy V conjugate G G z y ≐ meanEnergy Y (forLevel conjugate) G G x y) := by
  intro G z y h
  have avg := torus_sample Y V conjugate R t G G p z y f.andE₁ h.andE₁ h.andE₂
  have e := sample_energy _ _ _ _ _ _ _ _ _ _ _ _ (nonempty _ _ _ f) (conjugation_action _ _ _ _ f) avg
  exact e.eqTrans (energy_level _ _ _ _ _ _ _ _).eqSymm

theorem level_tests (c : Counts) (T V R t : PTm 2) (p r k s D z P b d u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    let w := parameters p N s
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] phaseTrace (character T) V conjugate R t G G p w y) →
    (Γ ⊢[PRAAx] price (support p r k s * ap2 (sumF c.size) D z) D (correlations V conjugate G G w y)) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G K x y w ortho fixedCoeff diag trace estimate
  have hn : Γ ⊢[PRAAx] le one N := by unfold N dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p N := .andI hp (.andI hn prime)
  have hg := nonempty p N s f
  have central := level_central coeff p N s x d u f fixedCoeff
  have transfer := trace_energy (character T) V R t p N s x d u f trace
  have bound := mass c V p r k s D z y hp prime hs hd h estimate
  exact .andI hg (.andI hg (.andI ortho (.andI central
    (.andI diag (positive_congr (qsub_congr (.eqRefl _) transfer) bound)))))

#print axioms trace_energy
#print axioms level_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
