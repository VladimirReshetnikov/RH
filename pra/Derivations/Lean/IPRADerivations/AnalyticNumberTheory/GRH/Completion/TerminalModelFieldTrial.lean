import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldBounds

/-! For a fixed pair, use just one computed root, at a precision covering both cofactor bounds and the product quotient. The test is two rational inequalities. Any label suffices. -/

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
open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (radius)
open TerminalLatticeSample.Pairing (strip)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def floorDen (P m G : PTm 1) := margin P m (strip G m) (radius P m)
def need (P m G : PTm 1) := required P m (strip G m) (radius P m)

def threshold (P m G H : PTm 1) :=
  cost (normalized P m) G H m (radius P m) * (floorDen P m G * floorDen P m H)

def trial (P m G H : PTm 1) :=
  succ (threshold P m G H) + (need P m G + need P m H)

def checks (P m G H i : PTm 1) : Fm PTm 1 :=
  let z := point P m (trial P m G H) i
  lower (atPoint (strip G m) m z) one (floorDen P m G) ⋏
    lower (atPoint (strip H m) m z) one (floorDen P m H)

theorem check_of_domain (g : Generated M x) {P m G H i : PTm 1}
    (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x)
    (hg : occurs G m (theory M x)) (hh : occurs H m (theory M x)) (hi : lt i m ∈ theory M x) :
    checks P m G H i ∈ theory M x := by
  have a : le (need P m G) (trial P m G H) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (le_trans (le_add_right _ _) (le_add_left _ _))
  have b : le (need P m H) (trial P m G H) ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (le_trans (le_add_left _ _) (le_add_left _ _))
  exact ⟨sampled_floor g hm hd (strip_nontrivial hg) hi a,
    sampled_floor g hm hd (strip_nontrivial hh) hi b⟩

theorem product_of_check (g : Generated M x) {P m G H i : PTm 1}
    (hm : le one m ∈ theory M x) (hi : lt i m ∈ theory M x)
    (e : checks P m G H i ∈ theory M x) :
    occurs (productRemainder (rows (normalized P m) m) G H m) m (theory M x) := by
  let u := trial P m G H
  have h : lt (threshold P m G H) u ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (le_add_right _ _)
  have d : le one u ∈ theory M x := close (maximal M x) (Γ := []) (by simp [Uses])
    (le_trans (Common.one_le_succ _) (le_add_right _ _))
  obtain ⟨hz,hf⟩ := root_at P m u i u hi d
    (close (maximal M x) (Γ := []) (by simp [Uses]) (le_refl u))
  exact witness g P G H m (radius P m) _ (floorDen P m G) (floorDen P m H) u hm
    (demand_positive _ _) (demand_positive _ _) h hz hf e.1 e.2

#print axioms check_of_domain
#print axioms product_of_check

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
