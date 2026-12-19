import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUnitPrice

/-! Undo both local changes in coordinates of an arbitrary rational
lattice B. The coordinate matrices U and V pull the columns of B
back through the two determinant actions. The changed action may
be singular. No cancellation of a Gram determinant occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open RationalMatrixProductDeterminant (product)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same lift mul assoc trans symm compose refl lift_product
  subst_same subst_lift subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinates (A B T m : PTm n) :=
  same (mul A (lift B m) m) (mul (lift B m) (lift T m) m) m

def pullback (D B U m : PTm n) :=
  same (mul D (mul (lift B m) (lift U m) m) m) (lift B m) m

ipra_subst coordinates [subst_same,subst_lift,subst_mul]
ipra_subst pullback [subst_same,subst_lift,subst_mul]

theorem descend (X Y D B T U m : PTm n)
    (change : Γ ⊢[PRAAx] same Y (mul X D m) m)
    (y : Γ ⊢[PRAAx] coordinates Y B T m) (u : Γ ⊢[PRAAx] pullback D B U m) :
    Γ ⊢[PRAAx] coordinates X B (product T U m) m := by
  unfold coordinates at y ⊢
  unfold pullback at u
  have a := compose (refl X m) (symm u)
  have d := symm (assoc (Γ := Γ) X D (mul (lift B m) (lift U m) m) m)
  have e := compose (symm change) (refl (mul (lift B m) (lift U m) m) m)
  have f := symm (assoc (Γ := Γ) Y (lift B m) (lift U m) m)
  have g := compose y (refl (lift U m) m)
  have h := assoc (Γ := Γ) (lift B m) (lift T m) (lift U m) m
  have k := compose (refl (lift B m) m) (symm (lift_product T U m (Γ := Γ)))
  have t := TerminalIndexedMatrix.trans a d
  have r := TerminalIndexedMatrix.trans e f
  have s := TerminalIndexedMatrix.trans g h
  have finish := trans (trans t r) (trans s k)
  exact finish

private theorem move_right (A D E m : PTm n)
    (ha : Γ ⊢[PRAAx] same (mul E A m) (mul A E m) m)
    (hd : Γ ⊢[PRAAx] same (mul E D m) (mul D E m) m) :
    Γ ⊢[PRAAx] same (mul E (mul D A m) m) (mul (mul D A m) E m) m := by
  have i := symm (assoc (Γ := Γ) E D A m)
  have j := compose hd (refl A m)
  have k := assoc (Γ := Γ) D E A m
  have l := compose (refl D m) ha
  have n := symm (assoc (Γ := Γ) D A E m)
  exact trans (trans (trans i j) k) (trans l n)

def restored (T U V m : PTm n) := product (product T V m) U m

theorem paired_coordinates (F D E X Y B T U V m : PTm n)
    (f : Γ ⊢[PRAAx] forward F D E X Y m)
    (y : Γ ⊢[PRAAx] coordinates (action F Y m) B T m)
    (u : Γ ⊢[PRAAx] pullback (action F D m) B U m)
    (v : Γ ⊢[PRAAx] pullback (action F E m) B V m) :
    Γ ⊢[PRAAx] coordinates (action F X m) B (restored T U V m) m := by
  let Z := mul (action F D m) (action F X m) m
  have g := move_right (action F X m) (action F D m) (action F E m) m
    (commute (Γ := Γ) F E X m) (commute F E D m)
  unfold forward at f
  have a := TerminalIndexedMatrix.trans f g
  have b := descend Z (action F Y m) (action F E m) B T V m a y v
  exact descend (action F X m) Z (action F D m) B (product T V m) U m (commute F D X m) b u

#print axioms descend
#print axioms paired_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
