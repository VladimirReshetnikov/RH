import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitExponentBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCompression
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitScalePower
import IPRADerivations.Foundations.GeneratedModels.BoxCellWeight

/-! # Bound a complementary table by comparing powers of one cell -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory scaleBox cellBox)
open LeanProofs.IPRA.RectangularSums (boxSum)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {A F D : PTm 3} {m B C T i j : PTm 1}

abbrev orbitValue (p : OrderProgram) (S n q : PTm 1) (V : PTm 2) (A : PTm 3) :=
  orbitMonomial V A p.E p.e S p.d q n (var 0)

/-- Complete the numerator to the denominator plus a constant table.
After cancellation the missing product times v is a power of the full product. -/
theorem SeedUnits.complement_product (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (ratio : matEq (orbitValue p S n q V A) (algMul p.E p.d v (orbitValue p S n q V F))
      p.d one ∈ theory M x)
    (fill : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
      (inst3 (A + D) k l (var 0) ≐ inst3 (scaleBox m one + F) k l (var 0)) ∈ theory M x) :
    matEq (algMul p.E p.d v (orbitValue p S n q V D))
      (powerValue p.E p.e p.d (orbitValue p S n q V one) m) p.d one ∈ theory M x := by
  have eq := orbitMonomial_congr p.E p.e S p.d V fill
  apply (t.orbitMonomial_unit F n u).cancel_right t.source
  unfold orbitValue at ratio ⊢
  ipra_derive [ord := t.source,ratio,eq,l := t.orbitMonomial_add V A D q n (var 0),
    r := t.orbitMonomial_add V (scaleBox m one) F q n (var 0),power := t.scale_power V one q m]
  ipra_alg_expr ord.andE₁.andE₁ with [ratio,eq,l,r,power]
  rw [l,r,ratio,power] at eq
  rw [← eq]
  ac_rfl

theorem SeedUnits.peak_exponent (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (a : UnitColumn M x p v)
    (h : UnitExpansion M x p (orbitValue p S n q V (cellBox i j)) T)
    (first : le (T * unitSize p.d p.D p.e)
      (unitSize p.d p.D (orbitValue p S n q V (cellBox i j))) ∈ theory M x)
    (b : le one B ∈ theory M x) (gap : le (two * B * C) T ∈ theory M x)
    (cap : le (unitSize p.d p.D (unitInverse p.E p.e p.d (orbitValue p S n q V one))) C ∈ theory M x)
    (mn : le m (boxSum D n q (var 0)) ∈ theory M x)
    (link : matEq (algMul p.E p.d v (orbitValue p S n q V D))
      (powerValue p.E p.e p.d (orbitValue p S n q V one) m) p.d one ∈ theory M x)
    (mix : le (unitSize p.d p.D (powerTimes p.E p.e p.d (orbitValue p S n q V (cellBox i j))
      (orbitValue p S n q V D) (boxSum D n q (var 0))))
      (pw B (boxSum D n q (var 0)) * unitSize p.d p.D p.e) ∈ theory M x) :
    le (boxSum D n q (var 0)) (unitSize p.d p.D v) ∈ theory M x :=
  h.exponent_le t.source (t.orbitMonomial_unit _ n u) a
    (t.orbitMonomial_unit one n u) (t.orbitMonomial_unit D n u) first b gap cap mn link mix

#print axioms SeedUnits.complement_product
#print axioms SeedUnits.peak_exponent

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
