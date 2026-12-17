import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSignRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeRows

/-! # Preparing a mixed lattice scan

The weighted scan uses full products with a separate projected rank
bound. A selected scan computes its actions from the section programs
and can switch to shared columns within the scan. The rank-based scan
also computes the two section programs from the selected ranks.
The search verifies those ranks by independence of initial columns and
proves the required determinant is nonzero. Its sign variant derives
the scalar tests from cancellation on the two retained matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

inductive MixedSections where
  | weighted
  | byRank
  | bySearch
  | bySigns
  | selected (sections : SelectedSections)

namespace MixedSections

variable {n : ℕ} {Γ : List (Fm PTm n)}

def program (s : MixedSections) (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :=
  match s with
  | .weighted => z.graphProgram d
  | .byRank | .bySearch | .bySigns => (z.rankSections d c K).program z d
  | .selected a => a.program z d

def rows (s : MixedSections) (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K F : PTm 2)
    (J u y m X q D i : PTm n) :=
  match s with
  | .weighted => v.rows d c K J u X q D i
  | .bySigns => v.signRows d c K F J u y m
  | .bySearch => v.searchRows d c K J u
  | .byRank => v.rankRows d c K J u
  | .selected a => a.rows v d c K J u

theorem ranked (s : MixedSections) (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K F : PTm 2)
    (J u y m X q D i : PTm n) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let p := (s.program z d' c K).prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] RationalMatrixFamilies.PairScan.nonzeroRows F K J u y m) →
    (Γ ⊢[PRAAx] s.rows v d' c K F J u y m X q D i) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  intro z d' p pos ord sim idx kept checks
  cases s with
  | weighted => exact v.ranked d c K J u X q D i pos ord sim idx checks
  | bySearch => exact v.search_ranked d c K J u X q D i pos ord sim idx checks
  | bySigns =>
    exact v.search_ranked d c K J u X q D i pos ord sim idx
      (v.search_of_sign_rows d c K F J u y m X q D i pos ord sim idx kept checks)
  | byRank =>
    exact (z.rankSections d' c K).ranked v d c K J u X q D i pos ord sim idx
      (v.select_rows d' c K J u checks)
  | selected a => exact a.ranked v d c K J u X q D i pos ord sim idx checks

#print axioms ranked

end MixedSections
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
