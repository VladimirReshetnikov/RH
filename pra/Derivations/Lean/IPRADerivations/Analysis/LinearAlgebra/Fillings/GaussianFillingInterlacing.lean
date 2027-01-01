import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchDiagram
import IPRADerivations.Combinatorics.OccupancyInterlacing
import IPRADerivations.Foundations.SequenceEntries

/-! # Computing the branching mask from two row profiles

Interlaced profiles make the corresponding heights differ by at
most one. Mark the columns that become shorter. This recovers
the entire second diagram, including the empty slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (interlaced subst_interlaced transpose_interlaced transpose_le)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_at quotient_lt)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_one_iff lt_bit_zero_of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open GaussianFillingBlocks (column subst_column diagram subst_diagram diagram_at height_at dimension_at columnHeight)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N R z y i d h k : PTm n} {f g : PTm 2}

private def dropBit : PTm 2 :=
  ltBit (height (entry (sndT (var 1)) (var 0))) (height (entry (fstT (var 1)) (var 0)))

def maskOf (D E d : PTm n) := sequence dropBit d (pairT D E)

ipra_subst maskOf

theorem mask_at (D E : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (maskOf D E d) i ≐ ltBit (height (entry E i)) (height (entry D i)) := by
  ipra_seq hi [dropBit,subst_ltBit,subst_height,subst_entry]

theorem lowerHeight_bit (short : Γ ⊢[PRAAx] lt h R) (bounds : Γ ⊢[PRAAx] le k h ⋏ le h (succ k)) :
    Γ ⊢[PRAAx] lowerHeight h R (ltBit k h) ≐ k := by
  ipra_cases (lt_or_le k h) as [drop,keep] with [short,bounds]
  · have on := (lt_bit_one_iff _ _).iffMpr drop
    have step := le_antisymm bounds.andE₂ drop
    exact (lowerHeight_drop h R (le_congr (.eqRefl _) on.eqSymm (le_refl one))).eqTrans
      ((congrPred step).eqTrans (pred_succ _))
  · exact (lowerHeight_keep short (lt_bit_zero_of_le keep)).eqTrans (le_antisymm keep bounds.andE₁)

def interlacedBlocks (f g : PTm 2) (M N z y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    interlaced f g (Syn.shift N) (pairT (var 0) (Syn.shift z)) (pairT (var 0) (Syn.shift y)))

ipra_subst interlacedBlocks

theorem interlaced_column (p : Γ ⊢[PRAAx] interlacedBlocks f g M N z y)
    (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    let a := columnHeight f i W N z
    let b := columnHeight g i W N y
    Γ ⊢[PRAAx] le b a ⋏ le a (succ b) := by
  have hj := quotient_lt hi
  rw [quotient_at] at hj
  apply transpose_interlaced
  ipra_elim p at (quo i W) with [hj] using [interlacedBlocks,subst_interlaced]

theorem lower_entry (p : Γ ⊢[PRAAx] interlacedBlocks f g M N z y)
    (room : Γ ⊢[PRAAx] lt N R) (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    let D := diagram f M W N R z
    let E := diagram g M W N (pred R) y
    Γ ⊢[PRAAx] entry (lower D (maskOf D E (M*W)) (M*W)) i ≐ entry E i := by
  intro D E
  refine (lower_at D _ hi).eqTrans (Prf.eqTrans ?_ (diagram_at g N (pred R) y hi).eqSymm)
  have lt' : Γ ⊢[PRAAx] lt (columnHeight f i W N z) R := lt_of_le_of_lt (transpose_le _ _ _ _) room
  ipra_rw [mask_at D E hi,dimension_at f N R z hi,height_at f N R z hi,height_at g N (pred R) y hi,
    lowerHeight_bit lt' (interlaced_column p hi)] using [subst_column,subst_lowerHeight,subst_ltBit]

theorem lower_eq (W : PTm n) (p : Γ ⊢[PRAAx] interlacedBlocks f g M N z y)
    (room : Γ ⊢[PRAAx] lt N R) :
    let D := diagram f M W N R z
    let E := diagram g M W N (pred R) y
    Γ ⊢[PRAAx] lower D (maskOf D E (M*W)) (M*W) ≐ E := by
  intro D E
  have eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (M*W)) ⟶
      entry (Syn.shift (lower D (maskOf D E (M*W)) (M*W))) (var 0) ≐ entry (Syn.shift E) (var 0)) := by
    dsimp only [D,E]
    ipra_enter [hi] with [p,room] using [subst_diagram,subst_lower,subst_maskOf,subst_interlacedBlocks]
    exact lower_entry p room hi
  apply sequence_eq_of_entries
  exact eq

#print axioms mask_at
#print axioms lowerHeight_bit
#print axioms subst_interlacedBlocks
#print axioms interlaced_column
#print axioms lower_entry
#print axioms lower_eq

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
