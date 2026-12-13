import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldConverse

/-! A fixed root precision and a fixed lower bound for every coefficient list. Both numbers are computed before evaluating any sample, using the solver terms without any supplied witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open RationalPolynomialGaussianEmbedding (coefficients)
open TerminalCrossCoprime (identity)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (radius)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def required (P m A R : PTm 1) := demand (offset P A m) R
def margin (P m A R : PTm 1) := demand (factor P A m) R

theorem floor_of_domain (g : Generated M x) {P A m R w : PTm 1}
    (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x)
    (ha : nontrivial A m (theory M x))
    (hz : bounded w R one ∈ theory M x)
    (hf : bounded (evaluate (original P m) w) one (required P m A R) ∈ theory M x) :
    lower (atPoint A m w) one (margin P m A R) ∈ theory M x := by
  have e := explicit_identity g hm hd ha
  let Δ := [identity (original P m) (coefficients A m) (offset P A m) (factor P A m),
    bounded w R one, bounded (evaluate (original P m) w) one (required P m A R)]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,e,hz,hf]
  exact close (maximal M x) use (floor_at (original P m) (coefficients A m)
    (offset P A m) (factor P A m) R w Prf.hyp0 Prf.hyp1 Prf.hyp2)

theorem sampled_floor (g : Generated M x) {P A m u i : PTm 1}
    (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x)
    (ha : nontrivial A m (theory M x)) (hi : lt i m ∈ theory M x)
    (hu : le (required P m A (radius P m)) u ∈ theory M x) :
    lower (atPoint A m (point P m u i)) one (margin P m A (radius P m)) ∈ theory M x := by
  obtain ⟨hz,hf⟩ := root_at P m u i _ hi (demand_positive _ _) hu
  exact floor_of_domain g hm hd ha hz hf

#print axioms floor_of_domain
#print axioms sampled_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
