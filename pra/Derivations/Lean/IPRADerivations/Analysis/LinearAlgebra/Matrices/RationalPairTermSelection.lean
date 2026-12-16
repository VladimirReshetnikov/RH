import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairTermLists

/-! # Obtain marked representatives without supplying any pair separators -/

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

theorem program_checks (P : PTm 2)
    (ok : Γ ⊢[PRAAx] T.checks C S mixed tag X g label d H s M B z y v x N Y R G b r f) :
    Γ ⊢[PRAAx] (T.program C (filter mixed tag X g)).checks C S mixed tag X g P label d
      H s M B z y v x N Y R G b r f := by
  unfold checks at ok
  ipra_rcases ok as ⟨support,ref,rows⟩
  unfold FrameProgram.checks
  have entry := rows.allOpen.wk.impE Prf.hyp0
  simp only [Syn.shift,subst_payload,subst_data] at entry
  ipra_enter [hw] with [support,ref] using [subst_supportedTable,subst_references,
    subst_data,subst_payload]
  exact .andI (fields_of_scan support ref hw entry.andE₁) entry.andE₂

theorem realized_of_checks
    (ok : Γ ⊢[PRAAx] T.checks C S mixed tag X g label d H s M B z y v x N Y R G b r f) :
    let D := T.program C (filter mixed tag X g)
    Γ ⊢[PRAAx] realizedRows C (D.list C) S mixed tag X g zero label d
      H s M B z y v x N Y R G b r f :=
  realized_of_chosen (chosen_of_marked (FrameProgram.marked_of_checks (program_checks zero ok)))

#print axioms realized_of_checks

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
