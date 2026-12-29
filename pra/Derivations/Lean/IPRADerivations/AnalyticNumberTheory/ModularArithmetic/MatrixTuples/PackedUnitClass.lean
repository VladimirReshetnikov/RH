import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct
import IPRADerivations.Analysis.Optimization.RationalArgmin

/-! # Class functions on packed units

The cyclic identity D(XY) = D(YX) on units is equivalent to invariance
under conjugation there. The bounded tests consult no values on singular
matrices and work for any modulus at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 20600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq subst_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 2} {p m x X Y L : PTm n}

def centralUnitRow (D : PTm 2) (p m x X : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  let prod := fun a b => inst2 D (mul P M M M a b) (Syn.shift x)
  Fm.all (lt (var 0) (size P M M) ⟶ frameTest P M M (var 0) ≐ one ⟶
    rationalEq (prod (Syn.shift X) (var 0)) (prod (var 0) (Syn.shift X)))

def centralUnits (D : PTm 2) (p m x : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  Fm.all (lt (var 0) (size P M M) ⟶ frameTest P M M (var 0) ≐ one ⟶
    centralUnitRow D P M (Syn.shift x) (var 0))

ipra_subst centralUnitRow [Syn.shift_subst,Syn.subst_shift,subst_size,subst_frameTest,
  subst_rationalEq,subst_inst2,subst_mul]
ipra_subst centralUnits [Syn.shift_subst,Syn.subst_shift,subst_size,subst_frameTest,subst_centralUnitRow]

theorem centralUnits_at (h : Γ ⊢[PRAAx] centralUnits D p m x)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (tx : Γ ⊢[PRAAx] frameTest p m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size p m m)) (ty : Γ ⊢[PRAAx] frameTest p m m Y ≐ one) :
    Γ ⊢[PRAAx] rationalEq (inst2 D (mul p m m m X Y) x) (inst2 D (mul p m m m Y X) x) := by
  ipra_specialize h at X as row with [hx,tx] using [centralUnits,subst_size,subst_frameTest,
    subst_centralUnitRow]
  ipra_elim row at Y with [hy,ty] using [centralUnitRow,subst_size,subst_frameTest,
    subst_rationalEq,subst_inst2,subst_mul]

def conjugateUnitRow (D : PTm 2) (p m x X : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  let G := Syn.shift X
  let A := conjugate P M G (frameInverse P M M G) (var 0)
  Fm.all (lt (var 0) (size P M M) ⟶ frameTest P M M (var 0) ≐ one ⟶
    rationalEq (inst2 D A (Syn.shift x)) (inst2 D (var 0) (Syn.shift x)))

def conjugateUnits (D : PTm 2) (p m x : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  Fm.all (lt (var 0) (size P M M) ⟶ frameTest P M M (var 0) ≐ one ⟶
    conjugateUnitRow D P M (Syn.shift x) (var 0))

ipra_subst conjugateUnitRow [Syn.shift_subst,Syn.subst_shift,subst_size,subst_frameTest,
  subst_rationalEq,subst_inst2,subst_conjugate,subst_frameInverse]
ipra_subst conjugateUnits [Syn.shift_subst,Syn.subst_shift,subst_size,subst_frameTest,
  subst_conjugateUnitRow]

theorem conjugateUnits_at (h : Γ ⊢[PRAAx] conjugateUnits D p m x)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (tx : Γ ⊢[PRAAx] frameTest p m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size p m m)) (ty : Γ ⊢[PRAAx] frameTest p m m Y ≐ one) :
    Γ ⊢[PRAAx] rationalEq (inst2 D (conjugate p m X (frameInverse p m m X) Y) x)
      (inst2 D Y x) := by
  ipra_specialize h at X as row with [hx,tx] using [conjugateUnits,subst_size,subst_frameTest,
    subst_conjugateUnitRow]
  ipra_elim row at Y with [hy,ty] using [conjugateUnitRow,subst_size,subst_frameTest,
    subst_rationalEq,subst_inst2,subst_conjugate,subst_frameInverse]

theorem conjugate_rotate (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m X L) :
    Γ ⊢[PRAAx] conjugate p m X L (mul p m m m Y X) ≐ mul p m m m X Y := by
  have u := le_trans Common.one_le_two hp
  exact (mul_eq _ _ _ _ (mul_assoc _ _ _ _ _ _ _ u).eqSymm (.eqRefl _)).eqTrans
    (mul_restore hp (basisChange_reverse hp b) (mul_lt _ _ _ _ _ u))

theorem centralUnits_of_conjugateUnits (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] conjugateUnits D p m x) :
    Γ ⊢[PRAAx] centralUnits D p m x := by
  dsimp only [centralUnits,centralUnitRow]
  ipra_enter [hx,tx,_hy,ty] with [hp,h] using [subst_conjugateUnits,subst_size,subst_frameTest,
    subst_rationalEq,subst_inst2,subst_mul]
  have r := conjugateUnits_at h hx tx (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    (frameTest_mul hp hx ty tx)
  ipra_rw [conjugate_rotate _ hp (.andI hx (frameInverse_spec tx))] at r using
    [subst_rationalEq,subst_inst2]
  exact r

theorem centralUnits_conjugate (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] centralUnits D p m x) (b : Γ ⊢[PRAAx] basisChange p m X L)
    (hy : Γ ⊢[PRAAx] lt Y (size p m m)) (ty : Γ ⊢[PRAAx] frameTest p m m Y ≐ one) :
    Γ ⊢[PRAAx] rationalEq (inst2 D (conjugate p m X L Y) x) (inst2 D Y x) := by
  have tx := frameTest_of b.andE₂.andE₁ b.andE₂.andE₂
  have tl := frameTest_of b.andE₁ (basisChange_reverse hp b)
  have r := centralUnits_at h (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp))
    (frameTest_mul hp hy tx ty) b.andE₂.andE₁ tl
  ipra_rw [frame_recovers hp b.andE₂.andE₂ hy] at r using [subst_rationalEq,subst_inst2]
  exact r

theorem conjugateUnits_of_centralUnits (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] centralUnits D p m x) :
    Γ ⊢[PRAAx] conjugateUnits D p m x := by
  dsimp only [conjugateUnits,conjugateUnitRow]
  ipra_enter [hx,tx,hy,ty] with [hp,h] using [subst_centralUnits,subst_size,subst_frameTest,
    subst_rationalEq,subst_inst2,subst_conjugate,subst_frameInverse]
  exact centralUnits_conjugate hp h (.andI hx (frameInverse_spec tx)) hy ty

#print axioms centralUnits_at
#print axioms conjugateUnits_at
#print axioms conjugate_rotate
#print axioms centralUnits_of_conjugateUnits
#print axioms centralUnits_conjugate
#print axioms conjugateUnits_of_centralUnits

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
