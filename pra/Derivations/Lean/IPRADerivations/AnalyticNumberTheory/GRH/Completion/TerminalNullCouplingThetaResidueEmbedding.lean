import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFullHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShrinkAtom
import IPRADerivations.Algebra.FiniteSeries.DescendHom

/-! # Reduce an embedding out of a parameter packet

The composite of the embedding and full reduction already ignores
multiples of p. Hence it is a homomorphism on the truncated base
algebra with zero defining relation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residue_embedding (f : PTm 2) (q p D R S U V F P T t x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D D R S U V)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] lt P (pw q F))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q F P T x)
    (scal : Γ ⊢[PRAAx] homNatScale f q D q F x) :
    let g := coeffChain f projectBody
    let y := pairT x (pairT p F)
    Γ ⊢[PRAAx] coeffHom g p D zero zero p F (residueRelation q p F P) t y ⋏
      ignoresProjection g projectBody y (pairT p D) := by
  intro g y
  have src := packet_hom p q D D R S U V packet
  have hq := packet.andE₂.andE₁
  have hd := packet.andE₂.andE₂.andE₁
  have hD := packet.andE₂.andE₂.andE₂.andE₁
  have dst := shrink_hom p D D hp hD (le_refl _)
  have small := le_trans Common.one_le_two hp.andE₁
  have big := le_trans Common.one_le_two hq
  have proj := project_linear q F p F small big hd (le_refl _)
  have lin := linear_reduction_chain f projectBody _ _ _ _ _ _ _ _
    (linear_reduction_of_hom _ _ _ _ _ _ _ _ _ _ hom scal) proj
  have red := projected_output f p F x small
  have fix : Γ ⊢[PRAAx] ignoresProjection g projectBody y (pairT p D) := by
    unfold ignoresProjection y g
    ipra_enter with [lin,red,small,big] using [subst_inst2,subst_linearReduction,subst_reducedOutput]
    exact (congrInst2 (coeffChain f projectBody) (project_body _ _ _) (.eqRefl _)).eqTrans
      (linear_residue _ _ _ _ _ _ _ big small lin red)
  have full := full_hom q p F P T t hq hp.andE₁ hd hF hP
  have chain := coeff_chain_hom f projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom full
  exact .andI (descend_hom g projectBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst chain fix) fix

#print axioms residue_embedding

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
