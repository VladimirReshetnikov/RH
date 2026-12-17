import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSource

/-! # Check only the nonzero amplitudes in the original term list

Each output has its own positive block and common residue. Zero
amplitudes allow padding without a valid motion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R : PTm 2} {M B m g t f y level N E a C i j : PTm n}

def item (X F A R : PTm 2) (m g t f y level N E a C i j : PTm n) :=
  let p := source N m g t f E C y
  let w := pairT i p
  neg (matEq (inst2 F j w) (zeroMat m m) m m) ⟶
    single (inst2 X j w) (inst2 A i p) (inst2 R i p) g t f N E a C level

def outputTerms (X F A R : PTm 2) (B m g t f y level N E a C i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    item X F A R (Syn.shift m) (Syn.shift g) (Syn.shift t) (Syn.shift f)
      (Syn.shift y) (Syn.shift level) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C)
      (Syn.shift i) (var 0))

def terms (X F A R : PTm 2) (M B m g t f y level N E a C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    outputTerms X F A R (Syn.shift B) (Syn.shift m) (Syn.shift g) (Syn.shift t) (Syn.shift f)
      (Syn.shift y) (Syn.shift level) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C) (var 0))

ipra_subst item [neg,subst_matEq,subst_zeroMat,subst_single,subst_source]
ipra_subst outputTerms [Syn.subst_shift,Syn.shift_subst,subst_item]
ipra_subst terms [Syn.subst_shift,Syn.shift_subst,subst_outputTerms]

theorem item_at (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] item X F A R m g t f y level N E a C i j := by
  ipra_specialize h at i as r with [hi] using [terms,subst_outputTerms]
  ipra_elim r at j with [hj] using [outputTerms,subst_item]

theorem screened_item (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y level N E a C)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j B) :
    let p := source N m g t f E C y
    let w := pairT i p
    (Γ ⊢[PRAAx] neg (matEq (inst2 (screened X F) j w) (zeroMat m m) m m)) →
    (Γ ⊢[PRAAx] single (inst2 X j w) (inst2 A i p) (inst2 R i p) g t f N E a C level) := by
  intro p w nz
  have eq : Γ ⊢[PRAAx] inst2 (screened X F) j w ≐ inst2 F j w := (surviving nz).andE₂
  ipra_rw [eq] at nz using [subst_matEq]
  exact (item_at h hi hj).impE nz

#print axioms item_at
#print axioms screened_item

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
