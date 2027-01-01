import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianInitialRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftControlGain

/-! # Starting a lift on a single column

The initial diagram contains the increasing filling selecting the
first rows in every column. Its image under the identity matrices
has norm one. Read the corresponding injection from the original
query, independently of the two class labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (seed seed_gram)
open GaussianFillingExtension (fits_diagram)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadCodedMatrixAlgebra (matId subst_matId)
open SpreadOrthogonalProjector (gram subst_gram)
open TerminalLiftPayload.Family (observationInput info)
open TerminalRateDiagramRows (blockWidth rowProgram)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def seedColumn :=
  seed (incoming s x t zero) (fullCount s.leftModulus x * blockWidth s x t)

theorem seed_column_gram :
    Γ ⊢[PRAAx] gram (seedColumn s x t) (levelWidth s x t zero) one ≐ matId one :=
  seed_gram (incoming_valid s x t zero)
    (fits_diagram rowProgram _ _ _ (add_le_add₂ (le_refl _)
      (mul_le_mul_right _ (Common.monus_le_self zero one))))

theorem read_seed (B D M L W e j t₀ a₀ J R i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (hw : Γ ⊢[PRAAx] W ≐ one)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let y := (adjusted s x t B D M L).y
    let o := observationInput t₀ a₀ x J R y i l h V (info d A T (var 0))
    let U := inst2 (queryReader (seedColumn s x t)) e o
    let w := inst2 (queryReader W) j o
    Γ ⊢[PRAAx] gram U (inst2 widthProgram zero o) w ≐ matId w := by
  intro y o U w
  have a : Γ ⊢[PRAAx] U ≐ seedColumn s x t := query_read d A T t₀ a₀ x J R y i l h V e _
  have b : Γ ⊢[PRAAx] w ≐ one := (query_read d A T t₀ a₀ x J R y i l h V j W).eqTrans hw
  have size := width_read s x t B D M L zero t₀ a₀ J R i l h V (info d A T (var 0)) src six large
  ipra_rw [a,b,size] using [subst_gram,subst_matId]
  exact seed_column_gram s x t

#print axioms seed_column_gram
#print axioms read_seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
