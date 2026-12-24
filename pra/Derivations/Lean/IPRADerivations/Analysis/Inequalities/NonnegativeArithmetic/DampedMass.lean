import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryRank
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalGeometricBlocks

/-! # Total mass of ranked damped weights

A rank bound controls the first C terms. At each later doubling,
the damping bound supplies the next slice of the geometric estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction)
open RationalArgmin (rationalLE)
open RationalFiniteSum (sum geometric_blocks)

variable {M : PRAModel} {x : M.V} {H W : PTm 2} {C m V y : PTm 1}

theorem ranked.damped_mass (data : ranked M x H W C m V y) (hc : le one C ∈ theory M x)
    (hm : le one m ∈ theory M x) :
    rationalLE (sum W (C*pw two (m*V)) y) (fraction (C+two*(m*C)) one) ∈ theory M x :=
  geometric_blocks data.start.2 fun _ _ hb ht _ hi => (data.slice hc hm hb ht hi).2

#print axioms ranked.damped_mass

end LeanProofs.IPRA.Analysis.BinaryDamping
