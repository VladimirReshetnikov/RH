import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSeedGain

/-! # Projection transport starting from the seed

The width-one initial space maps into the first flag space via
the selected seed. Applying the seed only on the first edge
gives the required local condition at every index. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (seed_fixed)
open GaussianFillingBlocks (assigned tag_covers)
open GaussianFillingBranch (initial_columns)
open GaussianFixedColumns (fixed_congr initial_carries)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadMatrixTrace (same)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (projection)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (observationInput info)
open TerminalLiftTuple (edge)
open TerminalRateDiagramRows (rowProgram)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem seed_column_fixed :
    let k := levelWidth s x t zero
    let v := seedColumn s x t
    Γ ⊢[PRAAx] same (rightMap (incomingProjection s x t zero) v k k one) v k one :=
  seed_fixed (incoming_valid s x t zero) (tag_covers _ _) (assigned rowProgram _ _ _ _ _)
    (initial_columns rowProgram _ _ _ _ _)

theorem Samples.start_carries (b : Samples) (D : PTm 1) (F : Program)
    (W B M L j J R path t₀ a₀ i l h V : PTm 1) (d : Data 1) (A T : PTm 1)
    (hw : Γ ⊢[PRAAx] W ≐ one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let f := b.startProgram s x t D W F
    let y := (adjusted s x t B D M L).y
    let o := observationInput t₀ a₀ x J R y i l h V (info d A T (var 0))
    Γ ⊢[PRAAx] f.carriesAt (levelProjector (queryReader W)) o path j := by
  intro f y o
  let e := edge F.radix o path j
  let w := info d A T (var 0)
  have size := (query_read d A T t₀ a₀ x J R y i l h V j W).eqTrans hw
  have seed := fixed_congr
    (incoming_read s x t B D M L zero t₀ a₀ J R i l h V w srcF six large)
    (query_read d A T t₀ a₀ x J R y i l h V e (seedColumn s x t))
    (width_read s x t B D M L zero t₀ a₀ J R i l h V w srcF six large) size
    (seed_column_fixed s x t)
  exact initial_carries (step := (b.program s x t D F).jet)
    (proj := projection rowProgram) (dim := widthProgram)
    (map := queryReader (seedColumn s x t)) (size := queryReader W) (e := e) (o := o)
    (fst_pair _ _) seed (b.program_carries s x t D F B M L j J R path t₀ a₀ i l h V d A T
      srcF srcG six large hj)

#print axioms seed_column_fixed
#print axioms Samples.start_carries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
