import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRankDiscriminant

/-! Specialize the per-mark determinant checks to an ordinary
discriminant D per summand. The two smaller determinant inputs
are the rescaled old block and the additional summand. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborAtlas (owner)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open GaussianRationalHorner (qmul)
open GaussianScalarDeterminant (scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rank_tests (A : Program) (T : Tables) (W : Matrices) (S : PTm 2) (D H : PTm 1)
    (p i f d x a : PTm n) :
    let z := pairT i x
    let y := pairT (succ i) x
    let M := inst1 A.base.size z
    let N := inst1 A.base.size y
    let u := pairT (inst2 T.complement d y) y
    let t := pairT (SpreadNeighborAtlas.owner d) y
    let X := inst2 W.map d y
    let s := inst2 S (SpreadNeighborAtlas.owner d) y
    let δ := inst1 D x
    let r := pairT (A.destination d y) z
    let b := pairT (A.slot d y) y
    (Γ ⊢[PRAAx] le (succ i) (inst1 H x)) →
    (Γ ⊢[PRAAx] integral X N) →
    (Γ ⊢[PRAAx] onColumns T.change (coordinate T.basis T.basis.first)
      (coordinate T.basis T.basis.second) p i f N (pairT d y) u X) →
    (Γ ⊢[PRAAx] qmul (GaussianRationalFiniteProduct.qprod (var 1) M a)
      (scalarDet (inst2 A.forms zero (pairT zero r)) M) ≐ signed (pw δ i) zero) →
    (Γ ⊢[PRAAx] SpreadNeighborBlockDeterminant.trailing
      (inst2 A.base.forms zero (pairT one b)) M N ≐ signed δ zero) →
    (Γ ⊢[PRAAx] scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N) →
    (Γ ⊢[PRAAx] agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u) →
    (Γ ⊢[PRAAx] integral s N) →
    (Γ ⊢[PRAAx] scalarDet s N ≐ signed (pw δ (succ i)) zero) →
    (Γ ⊢[PRAAx] volumeTests T W S (rankQuotient D H) (inst1 (rankCommon D H) x)
      p i f N d y (A.splitVolume a d z y)) := by
  intro z y M N u t X s δ r b h hx c old tail scale g hs v
  refine .andI hx (.andI c (.andI ?_ (.andI scale (.andI g
    (.andI hs (rank_multiple D H _ x h v))))))
  exact (GaussianRationalSyntheticDivision.qmul_congr old tail).eqTrans
    ((SpreadNeighborDeterminantScaling.natural_mul _ _).eqTrans
      ((SourceCoefficientReductionSignedScalar.signed_congr_parts
        (pw_succ δ i).eqSymm (.eqRefl _)).eqTrans v.eqSymm))

#print axioms rank_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
