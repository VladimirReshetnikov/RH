import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalChart

/-! Both reciprocal factors of the Mellin atom are bounded by one
on the right of the line `Re s = 2`, uniformly in the grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightAtomBound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code oneCode scale)
open FarRightPrincipalChart (chart_atom_factor chart_vertex_point point_lower re_shifted_numerator)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalLowerBounds (inverse_bound lower lower_from_representation)
open GaussianRationalMetric (bounded qsub qsub_represents)
open GaussianRationalReciprocal (bound_congr bounded_product_one qone reciprocal subst_reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open MellinBridgePower (atomFactor mellinPoint)
open RetainedHorizontalContourGeometry (point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_point_lower_one (a b j K : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) : Γ ⊢[PRAAx] lower (qsub (point a b j K) qone) one one := by
  let u := code (ZT.ofNat a) (⟨j,K⟩ : ZT n)
  let v := GaussianRootAlgebra.sub u (scale b oneCode)
  let r := b+monus a (two*b)
  have eq := natEq (eq_add_of_le left)
  have realSquare : ZT.toZ Γ (ComplexLogarithmRemainder.re v)^2 = (𝔞 r)^2 := by
    dsimp only [u,v,r]
    rw [re_shifted_numerator,eq]
    ipra_simps
    ring
  have rr : Γ ⊢[PRAAx] le (b*b) (r*r) := by
    dsimp only [r]
    ipra_le!
  exact lower_from_representation _ v b one one hb (le_refl _)
    (qsub_represents _ _ u (scale b oneCode) b hb (ofGaussian_represents _ b hb)
      (GaussianRationalReciprocal.qone_represents_scaled b))
    (le_congr (by ipra_ring) (by ipra_ring) (le_trans rr (DecayGridPoint.sq_le_normSq v r realSquare)))

theorem atom_unit_bound (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) :
    Γ ⊢[PRAAx] bounded (atomFactor (mellinPoint a b j (b*H) b) (b*b)) one one := by
  let s := point a b j (b*H)
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left + sl hb
  have read := chart_vertex_point J a b j H hb
  have inv {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] reciprocal x ≐ reciprocal y := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [e] using [subst_reciprocal]
  have atom := (chart_atom_factor J a b j H hb ha).eqTrans
    (qmul_congr (inv read) (inv (qsub_congr read (.eqRefl _))))
  exact bound_congr atom.eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one (inverse_bound s one one (le_refl _) (le_refl _)
        (point_lower a b j (b*H) hb (le_of_lt ha)))
      (inverse_bound (qsub s qone) one one (le_refl _) (le_refl _)
        (shifted_point_lower_one a b j (b*H) hb left)))

#print axioms shifted_point_lower_one
#print axioms atom_unit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightAtomBound
