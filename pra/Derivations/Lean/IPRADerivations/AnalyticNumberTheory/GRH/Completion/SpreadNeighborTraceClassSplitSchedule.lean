import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRepresentative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWitness

/-! Rank-dependent split primes for the conductor at the outer near cutoff. The floor may depend on both the rank and outer input. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open SourceCoefficientReductionSignedScalar (signed signed_zero subst_signed)
open SpreadNeighborAssembledForm (append subst_append)
open SpreadNeighborDiscriminantMatrix (scale scales scale_at subst_scale)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (cell_recovered subst_reciprocal)
open SpreadNeighborTraceProducts (basis_pair)
variable {D T L K N c : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (kron subst_kron)
variable (Y : Family) (Q : PTm 1)

open SpreadNeighborTraceReduction (level level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)
variable (X F : PTm 1)

def atOuter : PTm 1 := inst1 (level X) (sndT (var 0))
def schedule : PTm 1 := choose (atOuter X) F
def stageChart : Basis := adjoin (fstT (var 0)) Y.size B (basis (schedule X F) (atOuter X))

theorem at_outer (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (atOuter X) (pairT i x) ≐ inst1 (level X) x := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] (inst1 (level X) (sndT (var 0))) ≐ _
  simp only [subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_inst1]

theorem scheduled (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 (schedule X F) (pairT i x) ≐
      choose (inst1 (level X) x) (inst1 F (pairT i x)) := by
  unfold schedule choose
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x]
    (SpreadNeighborPrime.select PrimeWindowTowerFinalSubstitution.supplyThreshold (num 9239*atOuter X) F) ≐ _
  simp only [SpreadNeighborPrime.subst_select,PTm.subst_num,PTm.subst_mul]
  change Γ ⊢[PRAAx] SpreadNeighborPrime.select PrimeWindowTowerFinalSubstitution.supplyThreshold (num 9239*inst1 (atOuter X) (pairT i x))
    (inst1 F (pairT i x)) ≐ _
  ipra_rw [at_outer] using [SpreadNeighborPrime.subst_select]

theorem stage_prime (i x : PTm n) :
    let y := pairT i x
    let p := inst1 (schedule X F) y
    Γ ⊢[PRAAx] Primes.prime p ⋏ (rem p (progression (inst1 (level X) x)) ≐ one) ⋏ lt (inst1 F y) p := by
  dsimp only
  ipra_rw [scheduled] using [Fermat.subst_prime]
  exact prime_at_level X x _

#print axioms stage_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
