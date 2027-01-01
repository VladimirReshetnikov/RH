import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductList
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianUnitProductApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleScalar

/-! # Multiplying an unsigned response by the level scalar

Reduce the product before choosing a mesh. The height of the
unsigned polynomial pays for the error in the scalar. The scalar
itself is in the unit disk at either choice of sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianLevelScalar (bounded_of_reciprocal)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianUnitProductApproximation (precision positive approximate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMonicProductList (productList productDemand product_precision productDemand_positive)
open RationalMonicProductResidual (imaginaryUnit)
open TerminalGeneratorHankel (images)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeCyclic (scale scale_positive)
open TerminalLatticeSample (height height_at unscaled)
open TerminalLatticeSource (observed imaginaryCost observed_data radius residual_at)
open TerminalLiftPayload.Family (info read)
open TerminalRateSelected (certified)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I F J m K : PTm 1) {w : PTm 1}

def signedPolynomial := productList F (scalarPolynomial s x t I J m) K m

theorem sampled_product (d : Data 1) (A T U i j h u H D y : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] le (height F K m) H)
    (hs : Γ ⊢[PRAAx] le (imaginaryCost F J m (precision H D)) u)
    (hu : Γ ⊢[PRAAx] le (productDemand F (scalarPolynomial s x t I J m) K m (radius F m) (precision H D)) u)
    (gen : Γ ⊢[PRAAx] d.generator ≐ observed F m u)
    (hi : Γ ⊢[PRAAx] lt i m)
    (near : Γ ⊢[PRAAx] distanceBounded (value K m (entry d.generator i)) y one (precision H D)) :
    let ε := read (signReader J m) i j h U (info d A T (var 0))
    Γ ⊢[PRAAx] distanceBounded (value (signedPolynomial s x t I F J m K) m (entry d.generator i))
      (qmul (branchScalar s x t I ε) y) one D := by
  intro ε
  have hn := le_trans Common.one_le_two (prime_of_test cert.andE₂.andE₂.andE₁).andE₁
  have unit : Γ ⊢[PRAAx] bounded (branchScalar s x t I ε) one one :=
    bounded_of_reciprocal (pw_one_le hn _) (branchScalar_norm s x t I ε srcF srcG six large orig cert)
  have bound : Γ ⊢[PRAAx] bounded (value K m (entry d.generator i)) (height F K m) one := by
    ipra_rw [gen] using [subst_value,subst_entry]
    exact bound_congr (unscaled _ _ _ _ _ (scale_positive F K m) hi) (.eqRefl _) (.eqRefl _)
      (height_at F K m u i hm rank hi)
  have hp := positive H hd
  have a := sampled_scalar s x t I J m d A T U i j h F u _ srcF srcG six large orig cert hm rank square
    hp hs gen hi
  refine approximate hd unit (bounded_radius_mono_one cap bound) a near ?_
  ipra_rw [gen] using [subst_value,subst_entry,subst_qmul]
  have data := (observed_data F m u hm rank).andE₂.andE₁
  ipra_specialize data at i as hz with [hi] using [images]
  exact product_precision F _ K m _ _ _ hm hp hz
    (residual_at _ _ _ _ _ hm rank (productDemand_positive _ _ _ _ _ _ hp)
      hu hi)

#print axioms sampled_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
