import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyProgram

/-! Tests for a single live mark using the concrete family. The
old and new basis certificates are read from the raw candidate
table at the chosen representatives. The tail contributes the
same fixed trace determinant for every slot. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborAtlas (owner)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborRepeatedTrace (presented determinant tail)
open SpreadNeighborIdentity (normal subst_normal)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def referenceTests (F : Family) (x : PTm n) :=
  let C := inst2 F.reference zero x
  let m := F.width x
  le one m ⋏ normal C m ⋏ scalarDet C m ≐ signed (inst1 F.discriminant x) zero

ipra_subst referenceTests [Family.subst_width,subst_normal,subst_scalarDet,subst_signed]

def basisAt (A : Program) (F : Family) (t i x : PTm n) :=
  let z := pairT i x
  presented (inst2 (A.ordinaryTable F) t z) (inst2 F.reference zero x)
    (inst2 F.bases (A.reprAt t z) z) (F.width x) i (inst1 F.size z)

def familyMark (A : Program) (F : Family) (T : Tables) (W : Matrices) (p i d x : PTm n) :=
  let y := pairT (succ i) x
  let N := inst1 F.size y
  let u := pairT (inst2 T.complement d y) y
  let X := inst2 W.map d y
  let f := inst1 F.places x
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral (inst2 (A.ordinaryTable F) (SpreadNeighborAtlas.owner d) y) N ⋏
    A.basisAt F (A.destination d y) i x ⋏ A.basisAt F (SpreadNeighborAtlas.owner d) (succ i) x

theorem volume_of_mark (A : Program) (F : Family) (seed : PTm 1) (W : Matrices)
    (i d x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 F.split (pairT i x)))
    (h : Γ ⊢[PRAAx] le (succ i) (inst1 A.height x))
    (r : Γ ⊢[PRAAx] referenceTests F x) :
    let J := A.withFamily F
    let B := J.sized seed
    let T := (J.descend seed).install.finalTables
    let z := pairT i x
    let y := pairT (succ i) x
    let p := inst1 F.split z
    let N := inst1 F.size y
    (Γ ⊢[PRAAx] B.familyMark F T W p i d x) →
    (Γ ⊢[PRAAx] volumeTests T W (B.ordinaryTable F) (rankQuotient F.discriminant J.height)
      (inst1 (rankCommon F.discriminant J.height) x) p i (inst1 F.places x) N d y
      (B.splitVolume (inst1 F.adjust z) d z y)) := by
  intro J B T z y p N v
  ipra_obtain ⟨hx,c,g,hs,old,now⟩ := v
  ipra_obtain ⟨hm,normalC,hc⟩ := r
  refine rank_tests B T W (B.ordinaryTable F) F.discriminant J.height p i (inst1 F.places x) d x (inst1 F.adjust z)
    h hx c ?_ ?_ ?_ g hs (determinant hm hc now)
  · exact family_old B F (B.destination d y) i x _ hm hc old
  · exact (tail (F.size_step i x) (F.unscaled_tail zero (B.slot d y) i x normalC)).eqTrans hc
  · exact family_current B F (SpreadNeighborAtlas.owner d) i x hp

#print axioms volume_of_mark

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
