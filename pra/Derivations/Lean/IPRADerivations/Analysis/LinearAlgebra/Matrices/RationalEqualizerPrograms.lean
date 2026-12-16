import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerLabels
import IPRADerivations.Combinatorics.WeightedTests.SpreadMixedProgram
import IPRADerivations.Combinatorics.WeightedTests.SpreadSameProgram

/-! # Computing rate inputs from restricted equalizers

Each row supplies one pair of maps, a restriction and two positive rate factors.
The mixed case requires an unrestricted domain whenever the maps agree.
The same case permits the restriction to omit one dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

/-- Programs indexed by the row and its parameter. The ambient dimension
`dim` corresponds to `d` in `restrictionData`, while `d` is the rate divisor. -/
structure EqualizerPrograms where
  G : PTm 2
  A : PTm 2
  B : PTm 2
  m : PTm 2
  k : PTm 2
  X : PTm 2
  C : PTm 2
  w : PTm 2
  s : PTm 2
  r : PTm 2
  c : PTm 2
  dim : PTm 2
  e : PTm 2
  d : PTm 2
  T : PTm 2

namespace EqualizerPrograms

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rank (p : EqualizerPrograms) := monus p.k p.r
def tag (p : EqualizerPrograms) := monus p.dim p.c

theorem rank_at (p : EqualizerPrograms) (i x : PTm n) :
    inst2 p.rank i x = monus (inst2 p.k i x) (inst2 p.r i x) := by
  simp only [rank, inst2, PTm.subst_monus]

theorem tag_at (p : EqualizerPrograms) (i x : PTm n) :
    inst2 p.tag i x = monus (inst2 p.dim i x) (inst2 p.c i x) := by
  simp only [tag, inst2, PTm.subst_monus]

def agree (p : EqualizerPrograms) (i x : PTm n) :=
  matEq (inst2 p.A i x) (inst2 p.B i x) (inst2 p.m i x) (inst2 p.w i x * inst2 p.k i x)

def row (p : EqualizerPrograms) (i x : PTm n) :=
  let get := fun t => inst2 t i x
  le one (get p.d) ⋏ le one (get p.T) ⋏
  symmetric (get p.G) (get p.m) ⋏ positivePivots (get p.G) (get p.m) ⋏
  restrictionData (get p.G) (get p.A) (get p.B) (get p.m) (get p.k) (get p.X) (get p.C)
    (get p.w) (get p.s) (get p.r) (get p.c) (get p.dim) (get p.e)

def rows (p : EqualizerPrograms) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ p.row (var 0) (Syn.shift x))

def full (p : EqualizerPrograms) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (p.agree (var 0) (Syn.shift x) ⟶ inst2 p.e (var 0) (Syn.shift x) ≐ zero))

def same (p : EqualizerPrograms) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ p.agree (var 0) (Syn.shift x))

ipra_subst agree
ipra_subst row
ipra_subst rows [Syn.shift_subst, Syn.subst_shift]
ipra_subst full [Syn.shift_subst, Syn.subst_shift]
ipra_subst same [Syn.shift_subst, Syn.subst_shift]

theorem mixed_inputs (p : EqualizerPrograms) {N x : PTm n}
    (h : Γ ⊢[PRAAx] p.rows N x) (hf : Γ ⊢[PRAAx] p.full N x) :
    Γ ⊢[PRAAx] Rates.mixedInputs p.d p.T p.rank p.tag N x := by
  unfold Rates.mixedInputs
  ipra_enter [hi] using [subst_inst2]
  rw [rank_at, tag_at]
  have v := h.allOpen.wk.impE hi
  dsimp only [row] at v
  ipra_rcases v as ⟨hd,ht,hs,hp,hr⟩
  exact .andI hd (.andI ht (label_cases hs hp hr (hf.allOpen.wk.impE hi)))

theorem same_inputs (p : EqualizerPrograms) {N x : PTm n}
    (h : Γ ⊢[PRAAx] p.rows N x) (hsame : Γ ⊢[PRAAx] p.same N x) :
    Γ ⊢[PRAAx] Rates.sameInputs p.d p.T p.tag N x := by
  unfold Rates.sameInputs
  ipra_enter [hi] using [subst_inst2]
  rw [tag_at]
  have v := h.allOpen.wk.impE hi
  dsimp only [row] at v
  ipra_rcases v as ⟨hd,ht,hs,hp,hr⟩
  exact .andI hd (.andI ht (equal_label hs hp hr (hsame.allOpen.wk.impE hi)))

#print axioms mixed_inputs
#print axioms same_inputs

end EqualizerPrograms
end LeanProofs.IPRA.Analysis.RationalIndependentColumns
