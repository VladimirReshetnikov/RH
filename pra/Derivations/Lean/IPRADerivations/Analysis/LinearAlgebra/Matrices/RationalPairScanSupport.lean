import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermCompatibility

/-! # A single check per nonzero term supplies compatibility for either pair mask -/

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

def atOutput (T : TermTable) (C : FrameLattices) (X : PTm 2) (i B a y s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    T.entry C (Syn.shift i) (Syn.shift i * Syn.shift B + var 0) (Syn.shift a)
      (inst2 X (var 0) (pairT (Syn.shift i) (Syn.shift y))) (Syn.shift s))

def supportedTable (T : TermTable) (C : FrameLattices) (X g : PTm 2)
    (H s M B a y v : PTm n) :=
  blockDiagonal T.classes a H s ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (inst2 g (var 0) (Syn.shift v) ≐ zero) ⟶
      T.atOutput C X (var 0) (Syn.shift B) (Syn.shift a) (Syn.shift y) (Syn.shift s))

ipra_subst atOutput [Syn.subst_shift,Syn.shift_subst,subst_entry]
ipra_subst supportedTable [Syn.subst_shift,Syn.shift_subst,subst_blockDiagonal,subst_atOutput]

theorem output_at (ok : Γ ⊢[PRAAx] T.supportedTable C X g H s M B a y v)
    (hi : Γ ⊢[PRAAx] lt i M) (hg : Γ ⊢[PRAAx] neg (inst2 g i v ≐ zero)) :
    Γ ⊢[PRAAx] T.atOutput C X i B a y s := by
  ipra_elim ok.andE₂ at i with [hi,hg] using [subst_atOutput]

theorem entry_at (ok : Γ ⊢[PRAAx] T.atOutput C X i B a y s)
    (hk : Γ ⊢[PRAAx] lt k B) :
    Γ ⊢[PRAAx] T.entry C i (i*B+k) a (inst2 X k (pairT i y)) s := by
  ipra_elim ok at k with [hk] using [atOutput,subst_entry]

theorem term_entry {side : PTm 2}
    (ok : Γ ⊢[PRAAx] T.atOutput C X (inst2 (out K) w (data M B p)) B (data M B p) y s)
    (hk : Γ ⊢[PRAAx] lt (inst2 side w (data M B p)) B) :
    let a := data M B p
    let i := inst2 (out K) w a
    Γ ⊢[PRAAx] T.entry C i (inst2 (term K side) w a) a (inst2 X (inst2 side w a) (pairT i y)) s := by
  intro a i
  unfold i a
  ipra_rw [term_at] using [subst_entry]
  exact entry_at ok hk

theorem retained_compatible
    (ok : Γ ⊢[PRAAx] T.supportedTable C X g H s M B (data M B (payload H s z y v x)) y v)
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x))) :
    let K := filter mixed tag X g
    let a := data M B (payload H s z y v x)
    let t := inst2 (term K (row K)) w a
    let u := inst2 (term K (col K)) w a
    Γ ⊢[PRAAx] compatible T.source C K T.home t u a (inst2 T.metric (inst2 T.home t a) a)
      (inst2 T.form t a) (inst2 T.form u a) := by
  have h := retained hw
  have o := output_at ok h.andE₁ h.andE₂.andE₂.andE₂.andE₁
  exact compatible_of_positive _ ok.andE₁ (term_entry o h.andE₂.andE₁)
    (term_entry o h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂.andE₂.andE₂

#print axioms retained_compatible

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
