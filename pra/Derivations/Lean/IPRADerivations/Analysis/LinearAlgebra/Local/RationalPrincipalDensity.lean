import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalPacking
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalReflection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDenseTablePrefix

/-! # Linear lower density of the occupied ideal rows

Map the y translated columns to the rows in the principal class.
The row index determines the ideal and hence the input digit
code. This gives y occupied rows at cutoff C y. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def sampleRow (E e d D y v : PTm 1) : PTm 2 :=
  let up (t : PTm 1) := inst1 t (var 1)
  principalIndex (up E) (up e) (up d) (up D) (up v)
    (principalSample (up e) (up d) (up D) (up y) (var 0))

theorem sampleRow_at (E e d D y v i : PTm 1) :
    inst2 (sampleRow E e d D y v) i (var 0) =
      principalIndex E e d D v (principalSample e d D y i) := by
  simp only [inst2,sampleRow,subst_principalIndex,subst_principalSample,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {E e d D y v : PTm 1}

theorem principal_density (ord : orderData E e d D ∈ theory M x) :
    rowDensity M x E e d D (densityFactor e d D) := by
  intro y hy
  let v := densityFactor e d D * y
  have p := sample_packing ord hy
  refine p.count (sampleRow E e d D y v) _ ?_ ?_
  · intro i hi
    rw [sampleRow_at]
    ipra_derive [ord,ix := p.integral i hi,lx := p.live i hi,sx := p.small i hi]
    exact (principal_index ord ix lx sx).andE₁
  · intro i j hi hj eq
    rw [sampleRow_at,sampleRow_at] at eq
    ipra_derive [ord,ix := p.integral i hi,lx := p.live i hi,sx := p.small i hi,
      iy := p.integral j hj,ly := p.live j hj,sy := p.small j hj,eq]
    exact (principal_reflection ord ix lx sx iy ly sy eq).andE₁

#print axioms sampleRow_at
#print axioms principal_density

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
