import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairCommonReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowClassPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairingNonzero
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTermLift

/-! # Pair compatibility from the two individual terms of a positive pairing -/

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

/-- Coordinate classes describe the target blocks of the amplitude matrices.
Each output prescribes one reduction at a given reference. -/
structure TermTable where
  source : ListProgram
  classes : PTm 2
  home : PTm 2
  metric : PTm 2
  form : PTm 2
  residue : PTm 2

namespace TermTable

variable {T : TermTable}

def fields (T : TermTable) (C : FrameLattices) (i t h a : PTm n) :=
  let L := T.source
  let mark := inst2 (L.value C) t (pairT (inst2 T.home t a) a)
  L.liftAt C t (pairT h a) (inst2 T.metric h a) (inst2 T.form t a)
    (inst2 T.residue i (pairT h a)) ⋏
    L.withLabel.typed C t (FrameList.context mark h a)

def entry (T : TermTable) (C : FrameLattices) (i t a A s : PTm n) :=
  let h := inst2 T.home t a
  neg (matEq A (zeroMat s s) s s) ⟶
    supported T.classes a h A s s ⋏ T.fields C i t h a

ipra_subst fields [subst_liftAt,subst_typed,FrameList.subst_context]
ipra_subst entry [subst_matEq,subst_zeroMat,subst_supported,subst_fields]

theorem compatible_of_positive (K : PTm 2)
    (diag : Γ ⊢[PRAAx] blockDiagonal T.classes a H s)
    (l : Γ ⊢[PRAAx] T.entry C i t a A s) (r : Γ ⊢[PRAAx] T.entry C i u a D s)
    (pos : Γ ⊢[PRAAx] neg (rationalLE (hsInner H H A D s s) (natCode zero))) :
    Γ ⊢[PRAAx] compatible T.source C K T.home t u a (inst2 T.metric (inst2 T.home t a) a)
      (inst2 T.form t a) (inst2 T.form u a) := by
  have nz := nonzero_of_positive_pairing pos
  have left := l.impE nz.andE₁
  have right := r.impE nz.andE₂
  have same := (eq_of_positive diag left.andE₁ right.andE₁ pos).eqSymm
  have atLeft : Γ ⊢[PRAAx] T.fields C i u (inst2 T.home t a) a := by
    ipra_rw [← same] using [subst_fields]
    exact right.andE₂
  unfold compatible
  simp only [mark_at]
  exact .andI same (.andI (ListProgram.common_of_lifts left.andE₂.andE₁ atLeft.andE₁)
    (.andI left.andE₂.andE₂ atLeft.andE₂))

#print axioms compatible_of_positive

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
