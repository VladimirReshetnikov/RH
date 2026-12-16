import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanSupport

/-! # Recover the pair fields from term support and reference projection -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count row term term_bounds)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalLatticeBox.FrameLattices (ListProgram chartAt repAt)
open RationalLatticeBox (FrameLattices)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mixed : Bool} {tag X g P label d : PTm 2} {F : FrameList} {S : Reference}
variable {H s M B z y v x w N Y R G b r f : PTm n}
variable {C : FrameLattices} {a : PTm n} {K : PTm 2}


open RationalRowClass (blockDiagonal supported subst_blockDiagonal subst_supported eq_of_positive)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMetricTraceInequalities (hsInner nonzero_of_positive_pairing)
open RationalArgmin (rationalLE)
open GaussianRationalSyntheticBounds (natCode)
open RationalLatticeBox.FrameLattices.ListProgram (subst_typed subst_liftAt)
open FrameProgram (compatible ofTerms mark_at)

variable {i k m t u h A D : PTm n}

open LeanProofs.IPRA.Foundations.FilteredTriples (out col term_at subst_data subst_count)

namespace TermTable

variable {T : TermTable} {p : PTm n}

def program (T : TermTable) (C : FrameLattices) (K : PTm 2) :=
  ofTerms T.source C K T.home

def references (T : TermTable) (C : FrameLattices) (S : Reference)
    (K label d : PTm 2) (M B p N Y : PTm n) :=
  projects label d (T.program C K).project S.label S.divisor (count K M B p) N (data M B p) Y

ipra_subst references [subst_projects,subst_data,subst_count]

theorem fields_of_scan {budget : Fm PTm n}
    (ok : Γ ⊢[PRAAx] T.supportedTable C X g H s M B (data M B (payload H s z y v x)) y v)
    (ref : Γ ⊢[PRAAx] T.references C S (filter mixed tag X g) label d M B (payload H s z y v x) N Y)
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x)))
    (cap : Γ ⊢[PRAAx] budget) :
    let K := filter mixed tag X g
    let a := data M B (payload H s z y v x)
    Γ ⊢[PRAAx] frameChecks ((T.program C K).list C) S K X P label d w a H s y B N Y budget := by
  have projected := projects_at ref hw
  unfold program at projected
  rw [FrameProgram.project_at] at projected
  exact FrameProgram.frameChecks_of_compatible (retained_compatible ok hw) projected cap

/-- Only the chart count and list checks remain at the projected row.
The program already fixes the projection, labels and list filter. -/
def listChecks (T : TermTable) (C : FrameLattices) (S : Reference) (K : PTm 2)
    (w a M B Y R G b r f : PTm (n+1)) :=
  let D := T.program C K
  let E := D.choices K w a
  let h := inst2 D.project w a
  le (C.chartCount E.chart E.formCode E.actionCode r) R ⋏
    D.source.checks C (M*B) (D.context K w a) G b r (inst2 S.label h Y) f

def checks (T : TermTable) (C : FrameLattices) (S : Reference) (mixed : Bool)
    (tag X g label d : PTm 2) (H s M B z y v x N Y R G b r f : PTm n) :=
  let K := filter mixed tag X g
  let p := payload H s z y v x
  T.supportedTable C X g H s M B (data M B p) y v ⋏
    T.references C S K label d M B p N Y ⋏
    Fm.all (lt (var 0) (count K (Syn.shift M) (Syn.shift B) (Syn.shift p)) ⟶
      T.listChecks C S K (var 0) (Syn.shift (data M B p))
        (Syn.shift M) (Syn.shift B) (Syn.shift Y) (Syn.shift R) (Syn.shift G)
        (Syn.shift b) (Syn.shift r) (Syn.shift f))

#print axioms fields_of_scan

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
