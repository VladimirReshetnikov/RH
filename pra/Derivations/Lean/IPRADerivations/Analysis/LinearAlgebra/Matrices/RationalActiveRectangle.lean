import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActivePair

/-! # Test only the original matrix pairs with contributing labels

Each cell may use the mass of the inputs bearing its two labels.
The second label determines the piece under consideration. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalClearedSums (rectangle rowBounds splitMass subst_rowBounds subst_splitMass)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {mixed : Bool} {tag X L R W : PTm 2} {G H s N J a b z x y r j i : PTm n}

def activeRow (mixed : Bool) (tag X L R W : PTm 2) (G H s N J a b z x y r j i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    active mixed (inst2 tag (Syn.shift i) (Syn.shift z)) (Syn.shift j) ⟶
    inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift j ⟶
    rationalLE (multiply (natCode (Syn.shift r))
      (hsInner (Syn.shift G) (Syn.shift H) (inst2 X (Syn.shift i) (Syn.shift x))
        (inst2 X (var 0) (Syn.shift x)) (Syn.shift s) (Syn.shift s)))
      (natCode (splitMass L R W (Syn.shift J) (Syn.shift i) (var 0)
        (Syn.shift a) (Syn.shift b) (Syn.shift y))))

def activePairs (mixed : Bool) (tag X L R W : PTm 2) (G H s N J a b z x y r j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ activeRow mixed tag X L R W
    (Syn.shift G) (Syn.shift H) (Syn.shift s) (Syn.shift N) (Syn.shift J)
    (Syn.shift a) (Syn.shift b) (Syn.shift z) (Syn.shift x) (Syn.shift y)
    (Syn.shift r) (Syn.shift j) (var 0))

ipra_subst activeRow [Syn.subst_shift,Syn.shift_subst,subst_active]
ipra_subst activePairs [Syn.subst_shift,Syn.shift_subst]

private theorem active_row (h : Γ ⊢[PRAAx] activeRow mixed tag X L R W G H s N J a b z x y r j i) :
    Γ ⊢[PRAAx] rowBounds L R W (crossBody (factor mixed tag X) (kept tag X)) J N i a b y r
      (crossData G H s (arguments j s z x) (arguments j s z x)) := by
  unfold rowBounds
  ipra_enter [hk] using [subst_crossData,subst_arguments,subst_rationalLE,subst_inst3,subst_splitMass,
    subst_multiply,subst_natCode]
  exact active_pair (h.allOpen.wk.impE hk)

theorem active_rectangle (h : Γ ⊢[PRAAx] activePairs mixed tag X L R W G H s N J a b z x y r j) :
    Γ ⊢[PRAAx] rectangle L R W (crossBody (factor mixed tag X) (kept tag X)) J N N a b y r
      (crossData G H s (arguments j s z x) (arguments j s z x)) := by
  unfold rectangle
  ipra_enter [hi] using [subst_rowBounds,subst_crossData,subst_arguments]
  exact active_row (h.allOpen.wk.impE hi)

#print axioms active_rectangle

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
