import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizeEquality
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrefixStep

/-! # Tracking height and one evaluation through a partial product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlacePrefix (budget subst_budget)
open RationalMatrixAlgebra (matEq)

/-- h is the coefficient size and y is the evaluation at the fixed
place. The natural number m is its index in row order. -/
def prefixBound {n : ℕ} (c A Q X m a k h y : PTm n) :=
  le h (c * pw A k) ⋏ le (pw X k * y) (budget c Q X m a k)

ipra_subst prefixBound [subst_budget,pw]

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A Q D R L i j k m a v w : PTm 1}

theorem prefixBound_iff (g : PlaceRows) (i j : PTm 1)
    (b : UnitColumn M x p v) (b' : UnitColumn M x p w)
    (eq : matEq v w p.d one ∈ theory M x) :
    prefixBound c A Q X m a k (unitSize p.d p.D v) (g.size p.d i j v) ∈ theory M x ↔
    prefixBound c A Q X m a k (unitSize p.d p.D w) (g.size p.d i j w) ∈ theory M x := by
  have e := b.size_congr b' eq
  have d := g.size_matEq i j eq
  constructor
  · intro h
    ipra_derive [h,e,d]
    exact .andI (le_congr e (.eqRefl _) h.andE₁)
      (le_congr (congrMul (.eqRefl _) d) (.eqRefl _) h.andE₂)
  · intro h
    ipra_derive [h,e,d]
    exact .andI (le_congr e.eqSymm (.eqRefl _) h.andE₁)
      (le_congr (congrMul (.eqRefl _) d.eqSymm) (.eqRefl _) h.andE₂)

#print axioms prefixBound_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
