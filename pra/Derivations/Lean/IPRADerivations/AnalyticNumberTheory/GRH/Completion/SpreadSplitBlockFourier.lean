import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDetection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBlockReturn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutLevel

/-! Fourier inversion for the strict upper block support. Both
the support word and the dual word have explicit lengths.
The functional is arbitrary and can vary across places. -/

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

def blockPayload (p r k s B : PTm n) :=
  payload p (dimension r k) s (upper r k*s) B (blockParams r k s)

def dualLength (p r k s : PTm n) := pw p (capacity (dimension r k) s)

def blockDual := dualCode (complement blockDigits)

ipra_subst blockPayload
ipra_subst dualLength

theorem block_inversion (p r k s B d : PTm n) (prime : Γ ⊢[PRAAx] Primes.prime p) :
    let N := dimension r k
    let u := blockPayload p r k s B
    Γ ⊢[PRAAx] inversion blockDual (extension blockDigits blockReader) p N s (dualLength p r k s)
      u (pairT d (input p N s u)) := by
  intro N u
  have hn : Γ ⊢[PRAAx] le one N := by ipra_le! using [N,dimension]
  have f : Γ ⊢[PRAAx] field p N := .andI prime.andE₁ (.andI hn prime)
  exact complement_inversion blockDigits blockReader p N s (upper r k*s) (pairT r k) B d f
    (block_addresses _ _ _) (block_returns _ _ _)

theorem level_of_blocks (c : Counts) (T R t : PTm 2) (p r k s B P b d : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let G := survivors p N s
    let u := blockPayload p r k s B
    let K := coefficient b
    let x := pairT K P
    let y := pairT d (input p N s u)
    let w := pairT (support p r k s) (data p N s u)
    (Γ ⊢[PRAAx] orthogonal P G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      fixed coeff (forLevel conjugate) (Syn.shift G) (var 0) (Syn.shift x) (Syn.shift y))) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two)
      (qmul (naturalPoint (K*K)) (GaussianPolynomialDeterminantTerms.cell P zero zero)))) →
    (Γ ⊢[PRAAx] phaseTrace (character T) (extension blockDigits blockReader) conjugate R t G G p
      (parameters p N s) y) →
    (Γ ⊢[PRAAx] (c.withTally (matrixCode blockDigits) (formCode blockDigits) blockDual).tests
      p r k s (pred p * dualLength p r k s) w) →
    (Γ ⊢[PRAAx] (splitLevel T p N s P u).tests b d) := by
  intro N G u K x y w ortho central diag phase count
  have size := pw_one_le (le_trans Common.one_le_two prime.andE₁) (capacity N s)
  exact level_of_layout c blockDigits blockReader blockDual T R t p r k s (dualLength p r k s)
    B (blockParams r k s) P b d prime hs size (blocks_triangular _ _ _) (block_addresses _ _ _)
    ortho central diag phase (block_inversion _ _ _ _ _ _ prime) count

#print axioms block_inversion
#print axioms level_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
