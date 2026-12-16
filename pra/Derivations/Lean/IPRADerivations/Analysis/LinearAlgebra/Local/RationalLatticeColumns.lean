import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeLabel
import IPRADerivations.Foundations.ResidueAgreement
import IPRADerivations.Core.Descent

/-! # Residue labels for a list of integral columns

The lattice and its dimension may vary with the input. The columns
of one list are tested in a single basis. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (agree subst_agree recover)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)

structure Family where
  matrix : PTm 1
  width : PTm 1
  points : PTm 2

namespace Family

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : Family} {i x y N q : PTm n}

def labels (F : Family) : PTm 2 :=
  code (inst1 F.matrix (var 1)) (inst1 F.width (var 1)) (inst2 F.points (var 0) (var 1))

def aligned (F : Family) (x y : PTm n) :=
  inst1 F.matrix x ≐ inst1 F.matrix y ⋏ inst1 F.width x ≐ inst1 F.width y

def columns (F : Family) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integerRect (inst2 F.points (var 0) (Syn.shift x)) (inst1 F.width (Syn.shift x)) one)

def regular (F : Family) (N x q : PTm n) :=
  let A := inst1 F.matrix x
  let p := inst1 F.width x
  integerMatrix A p ⋏ nonzero (determinant A p) ⋏ le (weight A p) q ⋏ F.columns N x

def equivalent (F : Family) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    congruent (inst1 F.matrix (Syn.shift x)) (inst1 F.width (Syn.shift x))
      (inst2 F.points (var 0) (Syn.shift x)) (inst2 F.points (var 0) (Syn.shift y)))

ipra_subst aligned [subst_inst1]
ipra_subst columns [Syn.shift_subst,Syn.subst_shift,subst_integerRect,subst_inst1]
ipra_subst regular [subst_integerMatrix,subst_nonzero,subst_determinant,subst_weight,subst_columns,subst_inst1]
ipra_subst equivalent [Syn.shift_subst,Syn.subst_shift,subst_congruent,subst_inst1]

theorem at_index (F : Family) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 F.labels i x ≐
      code (inst1 F.matrix x) (inst1 F.width x) (inst2 F.points i x) := by
  ipra_eval [labels,subst_code,subst_inst1]

theorem point (h : Γ ⊢[PRAAx] F.columns N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integerRect (inst2 F.points i x) (inst1 F.width x) one := by
  ipra_elim h at i with [hi] using [columns,subst_integerRect,subst_inst1]

theorem below (h : Γ ⊢[PRAAx] F.regular N x q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 F.labels i x) q :=
  lt_of_lt_of_le (lt_congr (at_index _ _ _).eqSymm (.eqRefl _)
    (code_lt h.andE₁ h.andE₂.andE₁ (point h.andE₂.andE₂.andE₂ hi))) h.andE₂.andE₂.andE₁

#print axioms below

end Family
end LeanProofs.IPRA.Analysis.RationalCosetCode
