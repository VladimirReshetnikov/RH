import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbeddedColumns

/-! # Coordinates of a shifted block of columns

The newly occupied positions must all have the full old height.
For copied positions, only the top left corner of a group input
matters. A source column missed by the shift has height zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells subst_sameCells)
open GaussianFillingAction (assignedDimensions assigned_dimension_at)
open GaussianFillingBlocks (tag groups groups_at)
open TerminalFillingProductAction (dimension height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E X Y M W B r i t : PTm n}

def frontFull (E r M W B : PTm n) := Fm.all (lt (var 0) (Syn.shift (M*W)) ⟶
  lt (rem (var 0) (Syn.shift W)) (Syn.shift B) ⟶
    height (entry (Syn.shift E) (var 0)) ≐ Syn.shift r)

def corners (Y X r M W : PTm n) := Fm.all (lt (var 0) (Syn.shift (M*W)) ⟶
  sameCells (entry (Syn.shift Y) (var 0)) (entry (Syn.shift X) (quo (var 0) (Syn.shift W)))
    (Syn.shift r) (Syn.shift r))

ipra_subst frontFull [subst_height,subst_entry,rem]
ipra_subst corners [subst_sameCells,subst_entry,quo]

theorem frontFull_at (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (ht : Γ ⊢[PRAAx] lt t (M*W)) (front : Γ ⊢[PRAAx] lt (rem t W) B) :
    Γ ⊢[PRAAx] height (entry E t) ≐ r := by
  ipra_elim full at t with [ht,front] using [frontFull,subst_height,subst_entry,rem]

theorem corners_at (h : Γ ⊢[PRAAx] corners Y X r M W) (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    Γ ⊢[PRAAx] sameCells (entry Y t) (entry X (quo t W)) r r := by
  ipra_elim h at t with [ht] using [corners,subst_sameCells,subst_entry,quo]

theorem group_dimension (a : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (hi : Γ ⊢[PRAAx] lt i (M*W)) : Γ ⊢[PRAAx] dimension (entry D i) ≐ r :=
  (assigned_dimension_at a hi).eqTrans (groups_at r (quotient_lt hi))

theorem first_slots (ht : Γ ⊢[PRAAx] lt t (M*W)) (h : Γ ⊢[PRAAx] lt t B) :
    Γ ⊢[PRAAx] lt (rem t W) B := by
  have eq := (ZB.rowMajor_index M W t ht).andE₂.andE₂
  exact lt_of_le_of_lt (le_congr (.eqRefl _) eq.eqSymm (le_add_left _ _)) h

theorem copied_group (ht : Γ ⊢[PRAAx] lt t (M*W)) (copy : Γ ⊢[PRAAx] le B (rem t W)) :
    Γ ⊢[PRAAx] quo (monus t B) W ≐ quo t W := by
  ipra_rcases ZB.rowMajor_index M W t ht as ⟨_hp,hc,idx⟩
  have hw := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hc)
  have hk := lt_of_le_of_lt (Common.monus_le_self _ B) hc
  have split := idx.eqTrans (congrAdd (.eqRefl _) ((eq_add_of_le copy).eqTrans (add_comm _ _)))
  have old := (congrMonus (split.eqTrans (add_assoc _ _ _).eqSymm) (.eqRefl B)).eqTrans
    (add_monus _ _)
  exact (congrAp2 quoF old (.eqRefl W)).eqTrans
    (BlockSum.qr_block (i := quo t W) hw hk).andE₁

theorem missed (a : Γ ⊢[PRAAx] aligned D E M W B) (hi : Γ ⊢[PRAAx] lt i (M*W))
    (bad : Γ ⊢[PRAAx] lt (i+B) (M*W) ⟶ le B (rem (i+B) W) ⟶ Fm.bot) :
    Γ ⊢[PRAAx] height (entry D i) ≐ zero := by
  ipra_cases (zero_or_succ (height (entry D i))) as [empty,pos] with [a,hi,bad]
  · exact empty
  · have step := forward a hi (le_congr (.eqRefl _) pos.eqSymm (Common.one_le_succ _))
    exact .botE _ ((bad.impE step.andE₁).impE step.andE₂.andE₁)

#print axioms subst_frontFull
#print axioms subst_corners
#print axioms frontFull_at
#print axioms corners_at
#print axioms group_dimension
#print axioms first_slots
#print axioms copied_group
#print axioms missed

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
