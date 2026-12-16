import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockEqualizer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutPrograms
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutRates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiagonalGain

/-! # Pair entries from frame comparisons

Compute the rank by dividing the equalizer width by the block size.
Field linearity ensures that the division is exact. Equal maps
need no field or division hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (gain)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open Side (Frame)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V O e τ σ K E F F' d z : PTm n}
variable {A B R S r s G L W : PTm n}

def cleared (a : PairRow n) :=
  le one a.T ⋏ a.T ≐ a.x.cut.index*a.x.cut.weight ⋏ a.T ≐ a.y.cut.index*a.y.cut.weight

private theorem cleared_of_valid (a : PairRow n) {b : PTm n} (ht : Γ ⊢[PRAAx] le one a.T)
    (left : Γ ⊢[PRAAx] a.x.valid P H U V a.J O b a.j a.t e τ a.T a.M a.N a.f)
    (right : Γ ⊢[PRAAx] a.y.valid P H U V a.J O b a.j a.t e σ a.T a.M a.N a.f) :
    Γ ⊢[PRAAx] a.cleared := by
  unfold Side.valid at left right
  ipra_rcases left as ⟨_,_,_,_,_,_,lx,_⟩
  ipra_rcases right as ⟨_,_,_,_,_,_,ly,_⟩
  exact .andI ht (.andI lx ly)

def mixedEntry (a : PairRow n) :=
  le one a.disc ⋏ a.cleared ⋏
    ((a.rank ≐ zero ⋏ a.tag ≐ zero) ⋎ (le one a.rank ⋏ le a.tag (a.rank+one))) ⋏
    gain a.disc a.first a.second a.T (pw a.M (a.rank*a.f)) (pw two (a.rank*a.f))

def sameEntry (a : PairRow n) (z : PTm n) :=
  le one a.disc ⋏ a.cleared ⋏ le a.tag one ⋏ gain a.disc a.first a.second a.T z one

theorem mixed_entry (a : PairRow n) (v w : Frame n) {B₀ c : PTm n}
    (hf : Γ ⊢[PRAAx] le one a.f) (hl : Γ ⊢[PRAAx] le one a.l)
    (hm : Γ ⊢[PRAAx] le one a.M) (hn : Γ ⊢[PRAAx] le one a.N)
    (ht : Γ ⊢[PRAAx] le one a.T) (rows : Γ ⊢[PRAAx] e ≐ two*(two*a.f))
    (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (ij : Γ ⊢[PRAAx] integerMatrix a.J a.j)
    (sj : Γ ⊢[PRAAx] symmetric a.J a.j) (pj : Γ ⊢[PRAAx] positivePivots a.J a.j)
    (forward : Γ ⊢[PRAAx] v.valid a.x a.y E F F' a.j a.t d a.M σ)
    (back : Γ ⊢[PRAAx] w.valid a.y a.x E F' F a.j a.t d a.M τ) :
    let b := two*a.f*a.l
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] isRatField B₀ c (two*a.f)) →
    (Γ ⊢[PRAAx] isBlockAlgMat B₀ c a.l a.l (two*a.f) U) →
    (Γ ⊢[PRAAx] isBlockAlgMat B₀ c a.l a.l (two*a.f) V) →
    (Γ ⊢[PRAAx] a.x.lifted P H U V a.J O b a.j a.t e τ a.T a.M a.N a.f R A r d) →
    (Γ ⊢[PRAAx] a.y.lifted P H U V a.J O b a.j a.t e σ a.T a.M a.N a.f S B s d) →
    (Γ ⊢[PRAAx] a.x.compatible a.y H U V K b e) →
    (Γ ⊢[PRAAx] differenceIdentity P H U V A B G w.move R S L W d b r s) →
    (Γ ⊢[PRAAx] matEq U V b b ⟶ (a.x.cut.term ≐ zero ⋎ a.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] a.mixedEntry) := by
  intro b sp pp sh ph hu hv field ulin vlin left right eq link off
  have ker := RationalBlockRank.equalizer field ulin vlin sp pp
  have width := left.andE₁.andE₁.andE₂.andE₁.eqSymm.eqTrans ker
  have idx :=
    Division.quo_eq_mul (Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two hf)) width
  have full := ker.eqTrans (congrMul (.eqRefl _) idx.eqSymm)
  have labels := a.x.mixed_labels a.y hf sp pp sh ph left.andE₁ right.andE₁ eq rows full off
  have h := a.x.lifted_gain a.y v w hf hl hm hn ig ij sj pj forward back sp pp sh ph
    hu hv full left right eq link
  exact .andI h.andE₁ (.andI (a.cleared_of_valid ht left.andE₁ right.andE₁) (.andI labels h.andE₂))

theorem same_entry (a : PairRow n) (v w : Frame n)
    (hf : Γ ⊢[PRAAx] le one a.f) (hl : Γ ⊢[PRAAx] le one a.l)
    (hm : Γ ⊢[PRAAx] le one a.M) (hn : Γ ⊢[PRAAx] le one a.N)
    (ht : Γ ⊢[PRAAx] le one a.T) (rows : Γ ⊢[PRAAx] e ≐ two*(two*a.f))
    (ij : Γ ⊢[PRAAx] integerMatrix a.J a.j)
    (sj : Γ ⊢[PRAAx] symmetric a.J a.j) (pj : Γ ⊢[PRAAx] positivePivots a.J a.j)
    (forward : Γ ⊢[PRAAx] v.valid a.x a.y E F F' a.j a.t d a.M σ)
    (back : Γ ⊢[PRAAx] w.valid a.y a.x E F' F a.j a.t d a.M τ) :
    let b := two*a.f*a.l
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] a.x.valid P H U V a.J O b a.j a.t e τ a.T a.M a.N a.f) →
    (Γ ⊢[PRAAx] a.y.valid P H U V a.J O b a.j a.t e σ a.T a.M a.N a.f) →
    (Γ ⊢[PRAAx] a.x.compatible a.y H U V K b e) →
    (Γ ⊢[PRAAx] matEq U V b b) →
    (Γ ⊢[PRAAx] le z (a.x.minorValue H b e)) →
    (Γ ⊢[PRAAx] le z (a.y.minorValue H b e)) →
    (Γ ⊢[PRAAx] a.sameEntry z) := by
  intro b sp pp sh ph left right eq same mx my
  have hb := Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two hf) hl
  have label := a.x.cut.same_labels hf sp pp left.andE₁ left.andE₂.andE₁ rows same
  have h := a.x.diagonal_gain a.y v w hb sp pp sh ph hm hn ij sj pj forward back
    left right eq same mx my
  exact .andI h.andE₁ (.andI (a.cleared_of_valid ht left right) (.andI label h.andE₂))

#print axioms mixed_entry
#print axioms same_entry

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
