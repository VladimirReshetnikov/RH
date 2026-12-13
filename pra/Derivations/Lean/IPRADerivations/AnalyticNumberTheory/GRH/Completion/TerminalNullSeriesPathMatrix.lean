import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathRows

/-! The whole supported column is a fixed scalar times row products
of one rectangular matrix of raw entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.ConciseIPRA
namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem supported_product (p D I : PTm 1) (W : PTm 2) (N : PTm 1) (A : PTm 2)
    (J : PTm 1) (B : PTm 2) (m R k r H s : PTm 1)
    (live : a.supportedCell (theory M x) (linearSamples p D I W N A J B m R k r H) s)
    (d : PTm 1) :
    let i := cellOrder p N J m R H s
    let t := rem s (seriesStride p N J m R H)
    let f := atomRows (atomInputs p W N A J B m R k i t)
    (inst3 (linearSamples p D I W N A J B m R k r H) d s (var 0) ≐
      multiply (TerminalJetExponential.scalar p D I i) (pathBlock f (var 0) d (atomCount p J m i))) ∈ theory M x := by
  intro i t f
  obtain ⟨q,_,nz⟩ := live
  rw [linear_samples_at] at nz
  rw [linear_samples_at]
  have ctx := prepend nz (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  have eq := xi_flat_product p D I (inst2 W q (var 0)) N (inst2 A q (var 0)) J (inst2 B q (var 0)) m R k r i t
    (inst2 A d (var 0)) (inst2 B d (var 0)) (inst2 W d (var 0)) (item ctx 0)
  refine eq.eqTrans (multiply_congr (.eqRefl _) (Prf.eqTrans ?_ (atom_block _ _ _ _).eqSymm))
  rw [atom_inputs_at]
  exact .eqRefl _

#print axioms supported_product

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
