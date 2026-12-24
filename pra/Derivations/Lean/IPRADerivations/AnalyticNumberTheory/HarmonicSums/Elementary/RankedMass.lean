import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedMass
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DeterminantErrorSchedule

/-! # Reciprocal and damped mass bounds from a common rank estimate

Use the whole range of mV doublings for reciprocals. For damped weights
use blocks of m doublings and the resulting geometric bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (ranked)
open DeterminantErrorSchedule (mass)
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalFiniteSum (sum window_congr window_block window_zero)
open RationalOrderLaws (add_fractions_le rationalLE_add_nonneg)

variable {M : PRAModel} {x : M.V} {H W : PTm 2} {C m V y Z : PTm 1}

theorem reciprocal_mass (data : ranked M x H W C m V y) (hc : le one C ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    rationalLE (sum H (C*pw two (m*V)) y) (fraction (C+(m*V)*C) one) ∈ theory M x := by
  have hd : le one one ∈ theory M x := by ipra_derive []; exact le_refl _
  have block := window_block (f := H) (C := C) (s := zero) (k := m*V) (y := y) hd
    fun j hj i hi => (data.slice (b := zero) hc hm
      (by ipra_derive []; ipra_le!)
      (by ipra_derive [hj]; exact lt_congr (zero_add j).eqSymm (.eqRefl _) hj) hi).1
  ipra_derive [block,start := data.start.1]
  refine rationalLE_congr (window_congr H C y (zero_add _)) (.eqRefl _)
    (transitive block (transitive (rationalLE_add_nonneg ?_ (reflexive _))
      (add_fractions_le (le_refl one) (le_refl _))))
  exact rationalLE_congr (window_zero H C y).eqSymm (.eqRefl _) start

theorem ranked_mass (data : ranked M x H W C m V y) (hc : le one C ∈ theory M x)
    (hm : le one m ∈ theory M x) (hv : le one V ∈ theory M x)
    (hz : le (num 3*C) Z ∈ theory M x) :
    rationalLE (sum H (C*pw two (m*V)) y) (fraction (mass C m V) one) ∈ theory M x ∧
    rationalLE (sum W (C*pw two (m*V)) y) (fraction (m*Z) one) ∈ theory M x := by
  constructor
  · ipra_derive [hm,hv,h := reciprocal_mass data hc hm]
    refine transitive h (fraction_order _ _ _ _ (le_refl one) (le_refl one) ?_)
    ipra_le [mass] 2 * 𝔞 C * 𝔞 m * 𝔞 V + 𝔞 C * sl (Common.one_le_mul _ _ hm hv)
  · ipra_derive [hm,hz,h := data.damped_mass hc hm]
    refine transitive h (fraction_order _ _ _ _ (le_refl one) (le_refl one) ?_)
    ipra_le 𝔞 C * sl hm + 𝔞 m * sl hz

#print axioms reciprocal_mass
#print axioms ranked_mass

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
