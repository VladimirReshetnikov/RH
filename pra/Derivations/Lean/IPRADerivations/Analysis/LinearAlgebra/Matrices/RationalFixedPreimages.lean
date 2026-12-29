import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedColumns

/-! # Preimages in a common fixed space

A single preimage D of J under left multiplication by E suffices
to lift every matrix X fixed by J. The lift is DX. Injectivity on
the chosen fixed space gives uniqueness there. -/

set_option autoImplicit false
set_option maxHeartbeats 1390000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2}
  {N d z y j E D J X Y : PTm n}

def fixedPreimage (t A : PTm 2) (N d z y j E J D : PTm n) :=
  selectedFixed t A N d z y j D ⋏ matEq (matMul E D d d d) J d d

def hasFixedPreimage (t A : PTm 2) (N d z y j E J : PTm n) :=
  Fm.ex (fixedPreimage t A (Syn.shift N) (Syn.shift d) (Syn.shift z) (Syn.shift y)
    (Syn.shift j) (Syn.shift E) (Syn.shift J) (var 0))

def fixedInjectiveRow (t A : PTm 2) (N d z y j E X : PTm n) :=
  let l := Syn.shift d
  let f := fun M => matMul (Syn.shift E) M l l l
  Fm.all (selectedFixed t A (Syn.shift N) l (Syn.shift z) (Syn.shift y) (Syn.shift j) (var 0) ⟶
    matEq (f (Syn.shift X)) (f (var 0)) l l ⟶ matEq (Syn.shift X) (var 0) l l)

def injectiveOnFixed (t A : PTm 2) (N d z y j E : PTm n) :=
  Fm.all (selectedFixed t A (Syn.shift N) (Syn.shift d) (Syn.shift z) (Syn.shift y)
    (Syn.shift j) (var 0) ⟶ fixedInjectiveRow t A (Syn.shift N) (Syn.shift d) (Syn.shift z)
    (Syn.shift y) (Syn.shift j) (Syn.shift E) (var 0))

ipra_subst fixedPreimage [subst_selectedFixed,subst_matEq,subst_matMul]
ipra_subst hasFixedPreimage [Syn.shift_subst,Syn.subst_shift,subst_fixedPreimage]
ipra_subst fixedInjectiveRow [Syn.shift_subst,Syn.subst_shift,subst_selectedFixed,subst_matEq,subst_matMul]
ipra_subst injectiveOnFixed [Syn.shift_subst,Syn.subst_shift,subst_selectedFixed,subst_fixedInjectiveRow]

theorem injectiveOnFixed.cancel (i : Γ ⊢[PRAAx] injectiveOnFixed t A N d z y j E)
    (f : Γ ⊢[PRAAx] selectedFixed t A N d z y j X)
    (g : Γ ⊢[PRAAx] selectedFixed t A N d z y j Y)
    (e : Γ ⊢[PRAAx] matEq (matMul E X d d d) (matMul E Y d d d) d d) :
    Γ ⊢[PRAAx] matEq X Y d d := by
  ipra_specialize i at X as row with [f] using [injectiveOnFixed,subst_selectedFixed,subst_fixedInjectiveRow]
  ipra_elim row at Y with [g,e] using [fixedInjectiveRow,subst_selectedFixed,subst_matEq,subst_matMul]

theorem fixedPreimage.compose (s : Γ ⊢[PRAAx] fixedPreimage t A N d z y j E J D)
    (f : Γ ⊢[PRAAx] matEq (matMul J X d d d) X d d) :
    Γ ⊢[PRAAx] fixedPreimage t A N d z y j E X (matMul D X d d d) :=
  .andI (selectedFixed.compose X s.andE₁) (ipra_chain matEq_trans
    [matEq_symm (matMul_assoc _ _ _ _ _ _ _),matMul_congr_left X d d d s.andE₂,f])

theorem fixedPreimage.unique (i : Γ ⊢[PRAAx] injectiveOnFixed t A N d z y j E)
    (s : Γ ⊢[PRAAx] fixedPreimage t A N d z y j E J D)
    (f : Γ ⊢[PRAAx] selectedFixed t A N d z y j X)
    (g : Γ ⊢[PRAAx] matEq (matMul J (matMul E X d d d) d d d) (matMul E X d d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul D (matMul E X d d d) d d d) X d d := by
  have h := fixedPreimage.compose s g
  exact injectiveOnFixed.cancel i h.andE₁ f h.andE₂

#print axioms injectiveOnFixed.cancel
#print axioms fixedPreimage.compose
#print axioms fixedPreimage.unique

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
