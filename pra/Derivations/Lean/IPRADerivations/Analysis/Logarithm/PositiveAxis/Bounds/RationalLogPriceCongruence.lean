import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteRows

/-! # Equality of logarithmic prices on equal rational codes -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (subst_zceil)
open GaussianRootSchedule (subst_binaryLength)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_recode_left multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open RobinGamma (Pv Lv)
open RobinLogName (Nz Dz Un Ud Lz)
open RobinLogInterval (eb hiN hiD loN loD c3 c8 dt st Wt Bt)

namespace RationalLogarithmRate

open private choose from
  IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling

ipra_subst precision [subst_binaryLength]
ipra_subst exponentBound [eb,Search.mu,subst_ap2]
ipra_subst rounded [choose,ZT.subst_mul,ZT.subst_ofNat,ZT.subst_add,ZT.subst_sub,ZT.subst_neg,
  subst_zceil,hiN,hiD,loN,loD,c3,c8,dt,st,Wt,Bt,Nz,Dz,Un,Ud,Lz,Pv,Lv,eb,Search.mu,
  subst_ap2,pw,one,two]

end RationalLogarithmRate

namespace RationalFinitePart

open RationalLogarithmRate (Enclosure subst_precision subst_exponentBound subst_rounded)

ipra_subst logPrice [logRatio,Enclosure.atPrecision,subst_rounded,subst_precision,
  subst_exponentBound,subst_zabs,subst_numeratorOf,subst_denominatorOf]

theorem logPrice_congr {n : ℕ} {Γ : List (Fm PTm n)} {x y : PTm n} (N D : PTm n)
    (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] ZT.eq (logPrice (part N x) D) (logPrice (part N y) D) := by
  ipra_rw [h] using [ZT.subst_eq,subst_logPrice,subst_part]
  exact ZT.derive rfl

/-- A product already has a normalized code, so a second normalization
by multiplying by one leaves both endpoints of its price unchanged. -/
theorem product_cost {Δ : List (Fm PTm 2)} (a b : PTm 2) (u N D : PTm 1) :
    Δ ⊢[PRAAx] ZT.eq
      ((finiteRow (multiply scalarOne (multiply a b)) u N D).val (var 0) (var 1))
      ((finiteRow (multiply a b) u N D).val (var 0) (var 1)) := by
  have e : Δ ⊢[PRAAx] inst2 (multiply scalarOne (multiply a b)) (var 0) (Syn.shift u) ≐
      inst2 (multiply a b) (var 0) (Syn.shift u) := by
    simp only [inst2,subst_multiply,subst_scalarOne]
    exact (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_one_left _) (.eqRefl _)).eqTrans (multiply_recode_left _ _))
  simp only [finiteRow_read]
  exact logPrice_congr (Syn.shift N) (Syn.shift D) e

#print axioms logPrice_congr
#print axioms product_cost

end RationalFinitePart
end LeanProofs.IPRA.Analysis
