import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Colour fibres for equal-dimensional groups

Group p receives the consecutive global rows pR through pR + R − 1.
The colour of a global row is its quotient by R, and its index inside
the matching fibre is its remainder. The bounds also handle R = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient quotient_at)
open LeanProofs.IPRA.Foundations
open MasterCertificate (entry sequence sequence_decode)
open SequenceComposition (entry_congr)
open GaussianFillingBlocks (groups groups_at)
open SpreadMassFibers (covers)
open TerminalFillingProductAction (dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d M R y k i j : PTm n}

def uniformRowColours (M R : PTm n) := sequence quotient (M*R) R

def uniformColumnColours (g : PTm 2) (d y : PTm n) := sequence g d y

private def blockRows (p R : PTm n) := sequence (var 1 + var 0) R (p*R)

private def fibreBody (g : PTm 2) : PTm 2 :=
  blockRows (inst2 g (var 0) (sndT (var 1))) (fstT (var 1))

def uniformFibres (g : PTm 2) (d R y : PTm n) := sequence (fibreBody g) d (pairT R y)

ipra_subst [uniformRowColours,uniformColumnColours,blockRows,uniformFibres]

theorem uniform_row_colour (hi : Γ ⊢[PRAAx] lt i (M*R)) :
    Γ ⊢[PRAAx] entry (uniformRowColours M R) i ≐ quo i R := by
  rw [← quotient_at]
  exact sequence_decode _ hi

theorem uniform_column_colour (g : PTm 2) (y : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (uniformColumnColours g d y) k ≐ inst2 g k y :=
  sequence_decode _ hk

theorem uniform_fibre_at (g : PTm 2) (y : PTm n)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] entry (entry (uniformFibres g d R y) k) i ≐ inst2 g k y*R+i := by
  have e : Γ ⊢[PRAAx] entry (uniformFibres g d R y) k ≐ blockRows (inst2 g k y) R := by
    ipra_seq hk [fibreBody,subst_blockRows,subst_inst2]
  refine (entry_congr e (.eqRefl _)).eqTrans ?_
  ipra_seq hi [blockRows]

theorem uniform_dimension (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry D k) ≐ R := by
  refine (assigned_dimension_at a hk).eqTrans (groups_at _ ?_)
  ipra_elim c at k with [hk] using [covers,subst_inst2]

theorem uniform_listed (hk : Γ ⊢[PRAAx] lt k d) (hj : Γ ⊢[PRAAx] lt j (M*R))
    (colour : Γ ⊢[PRAAx] entry (uniformRowColours M R) j ≐ entry (uniformColumnColours g d y) k) :
    Γ ⊢[PRAAx] lt (rem j R) R ⋏ entry (entry (uniformFibres g d R y) k) (rem j R) ≐ j := by
  have hr := (QuotientCoordinates.bounds _ _ _ hj).andE₂
  have tag := (uniform_row_colour hj).eqSymm.eqTrans (colour.eqTrans (uniform_column_colour g y hk))
  exact .andI hr ((uniform_fibre_at g y hk hr).eqTrans
    ((congrAdd ((congrMul tag.eqSymm (.eqRefl _)).eqTrans (mul_comm _ _)) (.eqRefl _)).eqTrans
      (div_mod_eq _ _).eqSymm))

theorem uniform_member (c : Γ ⊢[PRAAx] covers g d M y)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i R) :
    let j := entry (entry (uniformFibres g d R y) k) i
    Γ ⊢[PRAAx] lt j (M*R) ⋏ entry (uniformRowColours M R) j ≐ entry (uniformColumnColours g d y) k := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have h := Order.mul_add_lt_mul hp hi
  have read := uniform_fibre_at g y hk hi
  have q := BlockSum.qr_block (i := inst2 g k y) (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)) hi
  exact .andI (lt_congr read.eqSymm (.eqRefl _) h) ((entry_congr (.eqRefl _) read).eqTrans
    ((uniform_row_colour h).eqTrans (q.andE₁.eqTrans (uniform_column_colour g y hk).eqSymm)))

#print axioms subst_uniformRowColours
#print axioms subst_uniformColumnColours
#print axioms subst_uniformFibres
#print axioms uniform_row_colour
#print axioms uniform_column_colour
#print axioms uniform_fibre_at
#print axioms uniform_dimension
#print axioms uniform_listed
#print axioms uniform_member

end LeanProofs.IPRA.Analysis.GaussianFillingAction
