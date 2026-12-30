import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedBoxSeries

/-! # Recovering the supported word from a sign-table address

A sign program reads a pair consisting of the radius and the entire
signed word. This works at every radius, even when the support test
leaves no primitive recursive bound on gaps between nonempty shells. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedBoxPoints

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxShell (word size index subst_word supported index_word)
open LeanProofs.IPRA.Foundations.VariableBlockTags (tag read subst_read read_tag prefix_entry tag_head)
open LeanProofs.IPRA.Foundations.VariableBlocks (block slot)
open GaussianSignedBoxSeries (base len len_at)
open GaussianSignedShell (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def param (x : PTm n) := sndT (sndT (sndT (sndT x)))
def width (x : PTm n) := fstT (sndT (sndT x))
def code (E : PTm 3) (H r p j : PTm n) := pairT r (word E H r p j)
def position (E : PTm 3) (r j x : PTm n) := tag (len E) (count x) r j x
def point (E : PTm 3) (i x : PTm n) :=
  let a := read (len E) (count x) i x
  code E (width x) (fstT a) (param x) (sndT a)

ipra_subst param
ipra_subst width
ipra_subst code [subst_word]
ipra_subst position [LeanProofs.IPRA.Foundations.VariableBlockTags.subst_tag,subst_count]
ipra_subst point [subst_code,subst_read,subst_count,subst_width,subst_param]

theorem param_at (H K p B : PTm n) :
    Γ ⊢[PRAAx] param (base H K p B) ≐ p := by
  unfold param
  ipra_pair_simp using [base]

theorem width_at (H K p B : PTm n) :
    Γ ⊢[PRAAx] width (base H K p B) ≐ H := by
  unfold width
  ipra_pair_simp using [base]

theorem point_at (E : PTm 3) (H K p B r j : PTm n) (hj : Γ ⊢[PRAAx] lt j (size E H r p)) :
    let x := base H K p B
    Γ ⊢[PRAAx] point E (position E r j x) x ≐ code E H r p j := by
  let x := base H K p B
  have e := read_tag (len E) (count x) r j x
    (lt_congr (.eqRefl j) (len_at E r H K p B).eqSymm hj)
  dsimp only [point,position]
  ipra_congr (code E (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [width_at H K p B,(congrFst e).eqTrans (fst_pair r j),param_at H K p B,
      (congrSnd e).eqTrans (snd_pair r j)] using [subst_code]

/-- No artificial rows occur in the finite table used to select a translation. -/
theorem prefix_point (E : PTm 3) (H K p B i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (GaussianSignedShell.size (len E) (base H K p B))) :
    let x := base H K p B
    let r := block (len E) (count x) i x
    let j := slot (len E) (count x) i x
    Γ ⊢[PRAAx] lt r (count x) ⋏ lt j (size E H r p) ⋏
      (position E r j x ≐ i) ⋏ (point E i x ≐ code E H r p j) ⋏
      le one r ⋏ le one (inst3 E (word E H r p j) r p) := by
  let x := base H K p B
  let r := block (len E) (count x) i x
  let j := slot (len E) (count x) i x
  have parts := prefix_entry (len E) (count x) i x hi
  ipra_rcases parts as ⟨hr,hj,back⟩
  have hs := lt_congr (.eqRefl j) (len_at E r H K p B) hj
  have eq := (tag_head (len E) (count x) r j x hr).eqTrans back
  refine .andI hr (.andI hs (.andI eq (.andI ?_ (supported hs))))
  have e := point_at E H K p B r j hs
  change Γ ⊢[PRAAx] point E (tag (len E) (count x) r j x) x ≐ code E H r p j at e
  ipra_rw [eq] at e using [subst_point]
  exact e

#print axioms param_at
#print axioms width_at
#print axioms point_at
#print axioms prefix_point

end LeanProofs.IPRA.Analysis.GaussianSignedBoxPoints
