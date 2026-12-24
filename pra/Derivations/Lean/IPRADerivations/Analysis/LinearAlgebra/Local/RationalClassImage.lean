import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitRow
import IPRADerivations.Foundations.BoundedLabelImage

/-! # The finite image of two tags on the active classes

Compute one table large enough for every class. Its first row
represents the principal class. Repeated rows with the same tags
share a single label, independent of the later Euler cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
structure ClassImage where
  E : PTm 1
  e : PTm 1
  d : PTm 1
  D : PTm 1
  F : PTm 2
  G : PTm 2

namespace ClassImage

open LeanProofs.IPRA.Foundations.BoundedClasses

variable {Γ : List (Fm PTm 1)} {b : ClassImage} {a u l j : PTm 1}

def width (b : ClassImage) := succ (pw (classBound b.d b.D) b.d)
def rows (b : ClassImage) := rowTotal b.E b.e b.d b.D b.width b.width
def address (b : ClassImage) (l : PTm 1) := indexClass b.E b.e b.d b.D b.width l
def seed (b : ClassImage) (a : PTm 1) := classSeed b.E b.e b.d b.D b.width a

def column (b : ClassImage) (f : PTm 2) : PTm 2 :=
  let up (x : PTm 1) := inst1 x (var 1)
  inst2 f (indexClass (up b.E) (up b.e) (up b.d) (up b.D) (up b.width) (var 0)) (var 1)

def key (b : ClassImage) := joint (b.column b.F) (b.column b.G)
def card (b : ClassImage) := size b.key b.rows (var 0)
def label (b : ClassImage) (a : PTm 1) := index b.key b.rows (var 0) (b.seed a)
def decode (b : ClassImage) (j : PTm 1) := b.address (rep b.key b.rows (var 0) j)

theorem column_at (b : ClassImage) (f : PTm 2) (l : PTm 1) :
    inst2 (b.column f) l (var 0) = inst2 f (b.address l) (var 0) := by
  change Syn.subst ![l,var 0] (b.column f) = _
  simp only [column,address,subst_inst2,subst_indexClass,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem rows_pos (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) :
    Γ ⊢[PRAAx] le one b.rows :=
  (unit_row ord (Common.one_le_succ _)).andE₁

theorem card_pos (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D) :
    Γ ⊢[PRAAx] le one b.card :=
  joint_size_pos _ _ _ (rows_pos ord)

theorem seed_spec (ord : Γ ⊢[PRAAx] orderData b.E b.e b.d b.D)
    (on : Γ ⊢[PRAAx] classBit b.E b.e b.d b.D a ≐ one) :
    Γ ⊢[PRAAx] lt (b.seed a) b.rows ⋏ (b.address (b.seed a) ≐ a) :=
  class_seed ord on (le_succ_self _)

theorem active (hl : Γ ⊢[PRAAx] lt l b.rows) :
    Γ ⊢[PRAAx] classBit b.E b.e b.d b.D (b.address l) ≐ one :=
  ((classRow_iff _ _ _ _ _ _ _).iffMp (index_entry hl).andE₁).andE₁

#print axioms column_at
#print axioms rows_pos
#print axioms card_pos
#print axioms seed_spec
#print axioms active

end ClassImage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
