import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMarkedVolume

/-! Supply the determinant through the two smaller blocks of a
raw split. The representative, the slot and the form used for the
comparison are computed by the rank program at each live mark. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open SourceCoefficientReductionSignedScalar (signed)
open SpreadNeighborAtlas (owner live bound subst_bound subst_live)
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

def volumeTests (T : Tables) (W : Matrices) (S L : PTm 2) (Δ p i f N d y V : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (SpreadNeighborAtlas.owner d) y
  let X := inst2 W.map d y
  let s := inst2 S (SpreadNeighborAtlas.owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    (V ≐ scalarDet s N) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral s N ⋏ qmul (SpreadNeighborAdjugate.factor (inst2 L (SpreadNeighborAtlas.owner d) y)) (scalarDet s N) ≐ signed Δ zero

def volumeAt (A : Program) (seed places : PTm 1) (F G : PTm 2) (Δ : PTm 1) (S R : PTm 2)
    (E : PTm 1) (p i s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      volumeTests T (B.chosenMaps F G E) S R (Syn.shift (inst1 Δ x)) (Syn.shift p) (Syn.shift i) (Syn.shift (inst1 places x))
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y)
        (B.splitVolume (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y)))

theorem isometry_of_volume (A : Program) (seed places Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (p i s x : PTm n)
    (g : Γ ⊢[PRAAx] A.volumeAt seed places F G Δ S R E p i s x) :
    Γ ⊢[PRAAx] A.isometryAt seed places F G Δ S R E p i s x := by
  ipra_obtain ⟨l,e,dim,items⟩ := g
  refine .andI l (.andI e (.andI dim ?_))
  ipra_enter [hb,hl] with [l,dim] using [subst_inst1,subst_bound,subst_live]
  have w := items.allOpen
  simp only [Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  ipra_obtain ⟨raw,hx,cols,det,t,u,h,c⟩ := (w.wk.wk.impE hb).impE hl
  have eq := marked_volume (A.sized seed) (A.descend seed).install.finalTables.matrices
    F G E _ _ _ _ l dim raw
  exact .andI raw (.andI hx (.andI cols (.andI (eq.eqTrans det) (.andI t (.andI u (.andI h c))))))

#print axioms isometry_of_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
