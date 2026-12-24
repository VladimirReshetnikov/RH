import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitContractionPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakShortening

/-! # Height descent for the balanced subgroup from a one-step inequality -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cellBox)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q C D E : PTm 1}

/-- For each inverse y, choose one cell whose seed contracts all test columns
up to a multiple of the size of their product with y. -/
theorem SeedUnits.descent (u : SeedUnits M x p V q) (t : PeriodicAction M x p S n)
    (pos : le one q ∈ theory M x)
    (den : le (unitSize p.d p.D (unitInverse p.E p.e p.d
      (orbitMonomial V one p.E p.e S p.d q n (var 0)))) C ∈ theory M x)
    (choose : ∀ {y}, UnitColumn M x p y →
      ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
        let v := orbitMonomial V (cellBox i j) p.E p.e S p.d q n (var 0)
        le (unitSize p.d p.D v) E ∈ theory M x ∧ UnitContraction M x p v y C D) :
    UnitShortening M x p (BalancedOrbit M x p S n q V)
      (D * (pw E (n * q) * unitSize p.d p.D p.e)) := by
  apply u.peak_shortening t
  intro w b large
  obtain ⟨i,j,hi,hj,cap,drop⟩ := choose (b.inverse t.source).1
  refine ⟨i,j,hi,hj,?_⟩
  have a := t.orbitMonomial_unit (cellBox i j) n u
  have r := ipra_fact [hn := t.positive,pos] => Common.one_le_mul n q hn pos
  have c := ((t.orbitMonomial_unit one n u).inverse t.source).1
  have hc := ipra_fact [low := c.size_pos t.source,den] => le_trans low den
  have big : lt (D * (pw E (n * q) * unitSize p.d p.D p.e)) (unitSize p.d p.D w) ∈ theory M x := by
    ipra_derive [large,hw := b.size_pos t.source]
    have k := OrderTactics.one_le_of_mul_left hw
    exact lt_of_lt_of_le large
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (height w p.d) k))
  ipra_derive [den,low := drop.power_drop t.source a b cap big hc r]
  exact lt_of_le_of_lt (mul_le_mul_right _ den) low

#print axioms SeedUnits.descent

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
