import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountAssembly

/-! # Normalizing raw values by ordinary arrow counts

Row i of the quotient uses the mass of the ordinary count list
at i. For a moved list we compare only the supported endpoints.
A bijection of the two lists at each source gives the mass equality.
No positivity is needed outside the support. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (divide subst_divide rationalEq_of_eq rationalEq_trans divide_rationalEq_congr)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalNaturalScaling (nat_nonzero)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f o b P Q F G d : PTm 2}
  {V U r K x u v i j H w z : PTm n}

private def quotientBody (f o : PTm 2) : PTm 3 :=
  let r := fstT (var 2)
  let V := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  divide (cell V (var 0) (var 1)) (natCode (ap2 (sumF f) r (inst2 o (var 0) x)))

def massQuotient (f o : PTm 2) (V r K x : PTm n) :=
  table (quotientBody f o) r K (pairT r (pairT V x))

ipra_subst massQuotient [subst_table,subst_pairT]

theorem massQuotient_at (f o : PTm 2) (V x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (massQuotient f o V r K x) i j ≐
      divide (cell V i j) (natCode (ap2 (sumF f) r (inst2 o i x))) := by
  ipra_table hi hj [quotientBody,subst_divide,subst_cell,subst_natCode,subst_ap2,subst_inst2]

def supportedValue (f : PTm 2) (V U r K i u v : PTm n) :=
  ap2 (sumF f) r u ≐ ap2 (sumF f) r v ⋏ matEq (nextRow V i K) U one K

ipra_subst supportedValue [subst_ap2,subst_matEq,subst_nextRow]

theorem arrowComparison.value (h : Γ ⊢[PRAAx] arrowComparison f b P Q F G r u v z)
    (eq : Γ ⊢[PRAAx] matEq (nextRow V i K) U one K) :
    Γ ⊢[PRAAx] supportedValue f V U r K i u v :=
  .andI (arrowComparison.mass h) eq

def rawSupport (f o : PTm 2) (V U r K u x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ neg (inst2 f (var 0) (Syn.shift u) ≐ zero) ⟶
    supportedValue f (Syn.shift V) (Syn.shift U) (Syn.shift r) (Syn.shift K) (var 0)
      (Syn.shift u) (inst2 o (var 0) (Syn.shift x)))

ipra_subst rawSupport [Syn.shift_subst,Syn.subst_shift,subst_supportedValue,subst_inst2]

theorem rawSupport.entry (h : Γ ⊢[PRAAx] rawSupport f o V U r K u x)
    (hi : Γ ⊢[PRAAx] lt i r) (nz : Γ ⊢[PRAAx] neg (inst2 f i u ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (massQuotient f o V r K x) i j)
      (divide (cell U zero j) (natCode (ap2 (sumF f) r u))) := by
  have eq : Γ ⊢[PRAAx] supportedValue f V U r K i u (inst2 o i x) := by
    ipra_elim h at i with [hi,nz] using [rawSupport,subst_supportedValue,subst_inst2]
  have pos := le_congr (.eqRefl one) eq.andE₁ (countMass_positive hi nz)
  refine rationalEq_of_eq ((massQuotient_at f o V x hi hj).eqTrans ?_)
  exact divide_rationalEq_congr (nat_nonzero _ pos)
    (rationalEq_trans (rationalEq_of_eq (nextRow_entry V i hj).eqSymm)
      (matEq_at eq.andE₂ (le_refl one) hj))
    (rationalEq_of_eq (natCode_congr eq.andE₁.eqSymm))

theorem rawSupport.normalize (h : Γ ⊢[PRAAx] rawSupport f o V U r K u x) :
    Γ ⊢[PRAAx] normalizedOnRow f (massQuotient f o V r K x) U r K u (ap2 (sumF f) r u) := by
  unfold normalizedOnRow rationalOnRow
  ipra_enter [hj,hi,nz] with [h] using [subst_rawSupport,subst_massQuotient,subst_inst2,
    subst_divide,subst_natCode,subst_cell,subst_rationalEq,subst_ap2]
  exact rawSupport.entry h hi nz hj

def rawRows (f o d : PTm 2) (V U H r K w x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    let u := inst2 d (var 0) (Syn.shift w)
    le one (ap2 (sumF f) (Syn.shift r) u) ⋏
      rawSupport f o (Syn.shift V) (Syn.shift U) (Syn.shift r) (Syn.shift K) u (Syn.shift x))

ipra_subst rawRows [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_ap2,subst_rawSupport]

theorem rawRows.normalize (h : Γ ⊢[PRAAx] rawRows f o d V U H r K w x) :
    Γ ⊢[PRAAx] normalizedOnRows f d (massQuotient f o V r K x) U H r K w := by
  unfold normalizedOnRows
  ipra_enter [hi] using [subst_ap2,subst_inst2,subst_normalizedOnRow,subst_massQuotient]
  have v := h.allOpen.wk.impE hi
  exact .andI v.andE₁ (rawSupport.normalize v.andE₂)

#print axioms massQuotient_at
#print axioms arrowComparison.value
#print axioms rawSupport.entry
#print axioms rawSupport.normalize
#print axioms rawRows.normalize

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
