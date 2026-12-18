import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearedSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSeedSource

/-! # The ordinary query with a computed source shape and local lift

Use paired copies of the stage-zero cell. The counter B starts at zero,
so the width is positive without an extra guard. The matrix W is still
an input. The source tests alone give no bounds on its moments or the
size of the selected determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadColumnBasis (seedWidth seed_positive seed_boxes seed_width)
open SpreadRamifiedIndex (interior)
open TerminalGainArchCofinal (level)
open TerminalReferenceGram (blank seed_index seed_length)

open RHEndpointUnit (cutoff)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request) (B : PTm 1)

theorem source_shape_formula :
    u.sourceShape r = (le one u.data.M ⋏ le one (u.s*two) ⋏ u.inputShape r) := rfl

def seeded : GaussianWitness :=
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let M := succ u.data.M
  let f := (TerminalGainCofinalSource.data S cutoffCoordinate t M (level S cutoffCoordinate t D)).placeCount
  let z := interior S cutoffCoordinate t D
  let h := { u.data.src with shape := blank, rows := zero, cell := zero, size := one
                             classes := succ B * two, height := one, box := zero }
  let a := { u.data.frame with power := succ u.data.frame.power }
  { u with s := seedWidth f z (succ B)
           data := { u.data with M := M, src := h, frame := a } }

theorem seeded_shape {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] (u.seeded r B).sourceShape r := by
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let D := fieldDiscriminant S
  let M := succ u.data.M
  let f := (TerminalGainCofinalSource.data S cutoffCoordinate t M (level S cutoffCoordinate t D)).placeCount
  let z := interior S cutoffCoordinate t D
  have pos := seed_positive (Γ := Γ) f z (Common.one_le_succ B)
  rw [source_shape_formula]
  refine .andI (Common.one_le_succ u.data.M)
    (.andI (Common.one_le_mul _ _ pos Common.one_le_two) ?_)
  dsimp only [inputShape]
  exact .andI (seed_index blank) (.andI (le_congr (.eqRefl _) (seed_length blank).eqSymm (le_refl one))
    (.andI (le_refl one) (.andI (le_refl one) (.andI (seed_width f z (succ B))
      (.andI (zero_le _) (seed_boxes f))))))

def pairedSource := (u.seeded r B).cleared r

theorem paired_raw :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.pairedSource r B).rawSource r :=
  (u.seeded r B).raw_of_shape r (u.seeded_shape r B) (Common.one_le_succ u.data.frame.power)

theorem paired_tests (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let g := projected r (((u.pairedSource r B).generated r).weighted.model r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.sourceTests r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) :=
  (u.pairedSource r B).source_of_raw r hN (u.paired_raw r B)

/-- At either request the only remaining input for this construction
is the global estimate on the actual generated witness. -/
def pairedAt (y : PTm 1) : Prop :=
  let R := (supplied y).actual cutoff y
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] (u.pairedSource R B).globalTests R

theorem paired_generated (y : PTm 1) (h : u.pairedAt B y) :
    let R := (supplied y).actual cutoff y
    (u.pairedSource R B).generatedAt y := by
  intro R
  exact .andI (u.paired_raw R B) h

#print axioms seeded_shape
#print axioms paired_raw
#print axioms paired_tests

end GaussianWitness

theorem rh_of_paired_sources (u v : GaussianWitness) (B C : PTm 1)
    (h : u.pairedAt B cutoff) (k : v.pairedAt C (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_generated_source _ _ (u.paired_generated B cutoff h) (v.paired_generated C (two*cutoff) k)

#print axioms rh_of_paired_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
