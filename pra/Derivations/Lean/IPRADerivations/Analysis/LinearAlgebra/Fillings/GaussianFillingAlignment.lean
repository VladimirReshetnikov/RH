import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Foundations.SignedRowMajor

/-! # Shifting columns inside fixed-width blocks

Each block reserves B new columns at the front. An old column of
positive height must still fit after the shift. The target dimensions
may grow. There is no lower bound on W or upper bound on B. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (transpose_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingBlocks (diagram subst_diagram height_at dimension_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E d M W B N R p k i t : PTm n}

/-- The initial selector of each target column is in range. -/
def fits (E d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  le (height (entry (Syn.shift E) (var 0))) (dimension (entry (Syn.shift E) (var 0))))

def moved (D E i t : PTm n) :=
  height (entry D i) ≐ height (entry E t) ⋏ le (dimension (entry D i)) (dimension (entry E t))

def alignedColumn (D E W B p k : PTm n) :=
  let i := p*W+k
  (le one (height (entry D i)) ⟶ lt (k+B) W) ⋏
  (lt (k+B) W ⟶ moved D E i (p*W+(k+B)))

def alignedBlock (D E W B p : PTm n) := Fm.all (lt (var 0) (Syn.shift W) ⟶
  alignedColumn (Syn.shift D) (Syn.shift E) (Syn.shift W) (Syn.shift B) (Syn.shift p) (var 0))

def aligned (D E M W B : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  alignedBlock (Syn.shift D) (Syn.shift E) (Syn.shift W) (Syn.shift B) (var 0))

ipra_subst fits [subst_height,subst_dimension,subst_entry]
ipra_subst moved [subst_height,subst_dimension,subst_entry]
ipra_subst alignedColumn [subst_moved,subst_height,subst_entry]
ipra_subst alignedBlock [subst_alignedColumn]
ipra_subst aligned [subst_alignedBlock]

theorem fits_at (h : Γ ⊢[PRAAx] fits E d) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (height (entry E i)) (dimension (entry E i)) := by
  ipra_elim h at i with [hi] using [fits,subst_height,subst_dimension,subst_entry]

theorem fits_diagram (f : PTm 2) (M W z : PTm n) (h : Γ ⊢[PRAAx] le N R) :
    Γ ⊢[PRAAx] fits (diagram f M W N R z) (M*W) := by
  unfold fits
  ipra_enter [hi] with [h] using [subst_diagram,subst_height,subst_dimension,subst_entry]
  ipra_scope i sh Δ shifting [N,R,z]
  exact le_congr (height_at f N' R' z' hi).eqSymm (dimension_at f N' R' z' hi).eqSymm
    (le_trans (transpose_le _ _ _ _) h)

theorem aligned_at (h : Γ ⊢[PRAAx] aligned D E M W B)
    (hp : Γ ⊢[PRAAx] lt p M) (hk : Γ ⊢[PRAAx] lt k W) :
    Γ ⊢[PRAAx] alignedColumn D E W B p k := by
  ipra_elim h at p with [hp] using [aligned,subst_alignedBlock] at k with [hk]
    using [alignedBlock,subst_alignedColumn]

private theorem moved_congr {i' t' : PTm n} (hi : Γ ⊢[PRAAx] i ≐ i') (ht : Γ ⊢[PRAAx] t ≐ t')
    (h : Γ ⊢[PRAAx] moved D E i' t') : Γ ⊢[PRAAx] moved D E i t := by
  ipra_rw [hi,ht] using [subst_moved]
  exact h

/-- Increasing the ambient dimension alone leaves every column in its original slot. -/
theorem aligned_zero {S : PTm n} (f : PTm 2) (M W N z : PTm n) (h : Γ ⊢[PRAAx] le R S) :
    Γ ⊢[PRAAx] aligned (diagram f M W N R z) (diagram f M W N S z) M W zero := by
  unfold aligned alignedBlock
  ipra_enter [hp,hk] with [h] using [subst_alignedColumn,subst_diagram]
  have hi := Order.mul_add_lt_mul hp hk
  refine .andI (.impI (lt_congr (add_zero _).eqSymm (.eqRefl _) hk.wk))
    (.impI (moved_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_zero _)) ?_))
  exact .andI ((height_at f _ _ _ hi.wk).eqTrans (height_at f _ _ _ hi.wk).eqSymm)
    (le_congr (dimension_at f _ _ _ hi.wk).eqSymm (dimension_at f _ _ _ hi.wk).eqSymm h.wk)

/-- Every active old column lands in the copied part of the same block. -/
theorem forward (h : Γ ⊢[PRAAx] aligned D E M W B) (hi : Γ ⊢[PRAAx] lt i (M*W))
    (active : Γ ⊢[PRAAx] le one (height (entry D i))) :
    Γ ⊢[PRAAx] lt (i+B) (M*W) ⋏ le B (rem (i+B) W) ⋏ moved D E i (i+B) := by
  ipra_rcases ZB.rowMajor_index M W i hi as ⟨hp,hk,idx⟩
  have c := aligned_at h hp hk
  ipra_rw [idx] at active using [subst_height,subst_entry]
  have room := c.andE₁.impE active
  have shift := (congrAdd idx (.eqRefl B)).eqTrans (add_assoc _ _ _)
  have hw := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hk)
  have r := (congrAp2 remF shift (.eqRefl W)).eqTrans
    (BlockSum.qr_block (i := quo i W) hw room).andE₂
  exact .andI (lt_congr shift.eqSymm (.eqRefl _) (Order.mul_add_lt_mul hp room))
    (.andI (le_congr (.eqRefl _) r.eqSymm (le_add_left _ _)) (moved_congr idx shift (c.andE₂.impE room)))

/-- Subtracting B at a copied target column recovers an in-range source column. -/
theorem backward (h : Γ ⊢[PRAAx] aligned D E M W B) (ht : Γ ⊢[PRAAx] lt t (M*W))
    (copy : Γ ⊢[PRAAx] le B (rem t W)) :
    Γ ⊢[PRAAx] lt (monus t B) (M*W) ⋏ moved D E (monus t B) t := by
  ipra_rcases ZB.rowMajor_index M W t ht as ⟨hp,hc,idx⟩
  have len := (eq_add_of_le copy).eqTrans (add_comm _ _)
  have room := lt_congr len (.eqRefl _) hc
  have hk := lt_of_le_of_lt (Common.monus_le_self _ B) hc
  have shift := idx.eqTrans (congrAdd (.eqRefl _) len)
  have old := (congrMonus (shift.eqTrans (add_assoc _ _ _).eqSymm) (.eqRefl B)).eqTrans (add_monus _ _)
  exact .andI (lt_of_le_of_lt (Common.monus_le_self _ B) ht)
    (moved_congr old shift ((aligned_at h hp hk).andE₂.impE room))

#print axioms subst_fits
#print axioms subst_moved
#print axioms subst_alignedColumn
#print axioms subst_alignedBlock
#print axioms subst_aligned
#print axioms fits_at
#print axioms fits_diagram
#print axioms aligned_at
#print axioms moved_congr
#print axioms aligned_zero
#print axioms forward
#print axioms backward

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
