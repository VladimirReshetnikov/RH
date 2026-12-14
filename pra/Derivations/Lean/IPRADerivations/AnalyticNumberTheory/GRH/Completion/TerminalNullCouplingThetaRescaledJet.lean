import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRescaledCoefficient

/-! An entrywise criterion before applying the degree factor.

The sufficient integrality bound uses d + floor(d/D) powers of p.
It implies the old bound with 2d powers even at degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open LeanProofs.IPRA.Foundations.BlockComplement
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

def rescaledJet (s : CurveBranch) (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1))
    (H c B b D I d : PTm 1) (G : PTm 2) : Prop :=
  let v := curveNetwork s a H d
  let q := pw a.p (d+d)
  let X := MonicBasis.basis q D one
  let L := volume v.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode (pw a.p (d+quo d D))) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ (h f g : PTm 2) (R S U V C T Z A k z u y : PTm 1),
    let Y := commonSource h v H c b D d R S C k z
    neg (dvd a.p k) ∈ Ω ∧ parameterPacket q a.p D I R S U V ∈ Ω ∧
    curveRows s Ω f a H b D I d T Z A B k u ∧
    factorInputs Ω h f g a.p (d+d) D R S X d L ((b*a.m)*H) z u y ∧
    ∀ j : PTm 1, word j →
      (entry Y (FiniteSeries.wordIndex d L j d) ≐
        rescaledCoefficient a.p D d R S U (inst2 G j (var 0))) ∈ Ω)

theorem factor_of_rescaled_jet (s : CurveBranch) (a : FamilyNetwork 1)
    (H c B b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : rescaledJet s a (theory M x) H c B b D I d G) :
    factorJet s a (theory M x) H c B b D I d G := by
  have base := prepend hp (prepend hs (by simp [Uses] : Uses (theory M x) []))
  refine ⟨fun j w => ?_, fun hd => ?_⟩
  · have ctx := prepend (jet.1 j w) base
    have ht := (block_complement_div_mod D d (item ctx 2).andE₁).andE₁
    exact close (maximal M x) ctx (scalar_drop _ _ _ _ (item ctx 1) ht (item ctx 0)).andE₁
  · obtain ⟨h,f,g,R,S,U,V,J,T,Z,A,k,z,u,y,hk,packet,rows,factors,read⟩ := jet.2 hd
    refine ⟨h,f,g,R,S,U,V,J,T,Z,A,k,z,u,y,hk,packet,rows,factors,?_⟩
    intro j l w _hl
    have ctx := prepend (read j w) (prepend (jet.1 j w) (prepend packet base))
    let v := curveNetwork s a H d
    exact close (maximal M x) ctx (rescaled_read a.p D I d (volume v.Q b a.m) R S U V
      (commonSource h v H c b D d R S J k z) j l (inst2 G j (var 0))
      (item ctx 3) (item ctx 2) (item ctx 1) (item ctx 0))

theorem comparison_of_rescaled_jet (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (H c B b D I C d : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (valid : s.guard a.p ∈ theory M x)
    (sq : (H*c ≐ B*B) ∈ theory M x) (hB : neg (dvd a.p B) ∈ theory M x)
    (hs : scales a.p D I C ∈ theory M x)
    (jet : rescaledJet s a (theory M x) H c B b D I d G) :
    comparison (curveNetwork s a H d) (theory M x) b D d G :=
  comparison_of_factor_jet s a gen H c B b D I C d G hp valid sq hB hs
    (factor_of_rescaled_jet s a H c B b D I C d G hp hs jet)

#print axioms factor_of_rescaled_jet
#print axioms comparison_of_rescaled_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
