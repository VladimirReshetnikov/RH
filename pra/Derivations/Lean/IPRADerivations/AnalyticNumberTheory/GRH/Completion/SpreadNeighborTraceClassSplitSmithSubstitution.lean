import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassCount

/-! Under the binders for the class product and class sum, the
same four integral bases and the same two transitions must be used.
Substitution commutes with the finite tensor construction. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open SpreadNeighborSplitChart (halfRank subst_frame subst_shear subst_invRoot)
open SpreadNeighborSplitWeak (modulus width)
open SpreadCodedKroneckerDeterminant (subst_kron)
open SpreadCodedMatrixAlgebra (subst_matId)
open SpreadCodedCyclotomicGramInverse (subst_iterWidth)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadCodedAdaptedNeighbor (subst_adaptedSplitBasis subst_adaptedSplitBasisInv)

variable {n m : ℕ}

def Bases.sub (σ : Fin n → PTm m) (f : Bases n) : Bases m :=
  ⟨Syn.subst σ f.L,Syn.subst σ f.R,Syn.subst σ f.H,Syn.subst σ f.K⟩

theorem sub_join (σ : Fin n → PTm m) (w u : PTm n) (f g : Bases n) :
    (join w u f g).sub σ = join (Syn.subst σ w) (Syn.subst σ u) (f.sub σ) (g.sub σ) := by
  simp only [Bases.sub,join,subst_kron]

theorem sub_power (σ : Fin n → PTm m) (p e : PTm n) :
    (powerBases p e).sub σ = powerBases (Syn.subst σ p) (Syn.subst σ e) := by
  simp only [powerBases,sub_join,pw,subst_ap2,PTm.subst_pred]
  simp only [Bases.sub,trivialBases,blockBases,subst_matId,subst_left,subst_right,subst_undo,
    subst_back,PTm.subst_zero,PTm.subst_pred,subst_ap2]

theorem sub_factors (σ : Fin n → PTm m) (E : PTm 2) (x : PTm n) (l : ℕ) :
    (factorBases E x l).sub σ = factorBases E (Syn.subst σ x) l := by
  induction l with
  | zero => simp only [factorBases,Bases.sub,trivialBases,subst_matId,one,PTm.subst_succ,PTm.subst_zero]
  | succ l ih =>
    simp only [factorBases,sub_join,sub_power,ih,subst_iterWidth,subst_inst2,pw,subst_ap2,
      PTm.subst_mul,PTm.subst_pred,PTm.subst_num]

theorem sub_tower (σ : Fin n → PTm m) (s e : PTm n) :
    (towerBases s e).sub σ = towerBases (Syn.subst σ s) (Syn.subst σ e) := by
  simp only [towerBases,sub_factors,subst_pairT]

theorem subst_L (σ : Fin n → PTm m) (s e : PTm n) :
    Syn.subst σ (towerBases s e).L = (towerBases (Syn.subst σ s) (Syn.subst σ e)).L :=
  congrArg Bases.L (sub_tower σ s e)
theorem subst_R (σ : Fin n → PTm m) (s e : PTm n) :
    Syn.subst σ (towerBases s e).R = (towerBases (Syn.subst σ s) (Syn.subst σ e)).R :=
  congrArg Bases.R (sub_tower σ s e)
theorem subst_H (σ : Fin n → PTm m) (s e : PTm n) :
    Syn.subst σ (towerBases s e).H = (towerBases (Syn.subst σ s) (Syn.subst σ e)).H :=
  congrArg Bases.H (sub_tower σ s e)
theorem subst_K (σ : Fin n → PTm m) (s e : PTm n) :
    Syn.subst σ (towerBases s e).K = (towerBases (Syn.subst σ s) (Syn.subst σ e)).K :=
  congrArg Bases.K (sub_tower σ s e)

ipra_subst frameX [subst_frame,subst_shear,subst_invRoot,modulus,pw,subst_ap2]
ipra_subst frameY [SpreadNeighborSplitChart.subst_back,subst_shear,subst_invRoot,modulus,pw,subst_ap2]
ipra_subst fixedData [subst_L,subst_R,subst_H,subst_K,subst_halfRank,subst_residual,
  subst_frameX,subst_frameY]

theorem subst_inbound (σ : Fin n → PTm m) (s e p k : PTm n) :
    Syn.subst σ (inbound s e p k) =
      inbound (Syn.subst σ s) (Syn.subst σ e) (Syn.subst σ p) (Syn.subst σ k) := by
  simp only [← input_eq,subst_adaptedSplitBasisInv,subst_unchart,subst_frameY,subst_H,subst_K,
    subst_halfRank,two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

theorem subst_outbound (σ : Fin n → PTm m) (s e p k : PTm n) :
    Syn.subst σ (outbound s e p k) =
      outbound (Syn.subst σ s) (Syn.subst σ e) (Syn.subst σ p) (Syn.subst σ k) := by
  simp only [← output_eq,subst_adaptedSplitBasis,subst_chart,subst_frameX,subst_L,subst_R,
    subst_halfRank,two,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

#print axioms sub_join
#print axioms sub_power
#print axioms sub_factors
#print axioms sub_tower
#print axioms subst_L
#print axioms subst_R
#print axioms subst_H
#print axioms subst_K
#print axioms subst_inbound
#print axioms subst_outbound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
