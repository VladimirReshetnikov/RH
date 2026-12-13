import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableFilling

/-! Associativity and the unit laws used when evaluating a filling in the lifted algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem assoc (p F S H A B C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H (liftMul p F S H A B) C ≐
      liftMul p F S H A (liftMul p F S H B C) := by
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  exact monic_raw_residue_tensor_assoc _ F (prescribedMonicWord p (succ H) F) S A B C hq hF
    (lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq))

theorem shuffle (p F S H A B C D : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H (liftMul p F S H A B) (liftMul p F S H C D) ≐
      liftMul p F S H (liftMul p F S H A C) (liftMul p F S H B D) := by
  refine (assoc _ _ _ _ _ _ _ hp hF).eqTrans (Prf.eqTrans ?_ (assoc _ _ _ _ _ _ _ hp hF).eqSymm)
  refine product_congr _ _ _ (.eqRefl _) ?_
  exact (assoc _ _ _ _ _ _ _ hp hF).eqSymm.eqTrans
    ((product_congr _ _ _ (lift_comm _ _ _ _ _ _ hp hF) (.eqRefl _)).eqTrans (assoc _ _ _ _ _ _ _ hp hF))

theorem unit_square (p F S H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let u := unit (liftPacket p F S H)
    Γ ⊢[PRAAx] liftMul p F S H u u ≐ u := by
  intro u
  have eq := lift_unit_monomial p F S H hp hF
  exact (product_congr _ _ _ eq eq).eqTrans
    ((lift_mul_monomial p F S H zero zero hp (lt_congr (zero_add zero).eqSymm (.eqRefl _) hF)).eqTrans
      ((monomial_congr _ (zero_add zero)).eqTrans eq.eqSymm))

theorem unit_fold (f : PTm 2) (p F S H N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H (unit (liftPacket p F S H)) (liftedProduct f p F S H N x) ≐
      liftedProduct f p F S H N x := by
  ipra_induct N using [subst_liftedProduct,subst_liftMul,subst_liftPacket,subst_unit]
  · unfold liftedProduct
    ipra_rw [product_fold_zero] using [subst_liftMul]
    exact unit_square _ _ _ _ hp hF
  · ipra_step [ih] with [hp,hF] using [subst_prime,subst_liftedProduct,subst_liftMul,subst_liftPacket,subst_unit]
    ipra_scope j sh Δ shifting [p,F,S,H,x]
    have eq : Δ ⊢[PRAAx] liftedProduct f p' F' S' H' (succ j) x' ≐
        liftMul p' F' S' H' (liftedProduct f p' F' S' H' j x') (inst2 f j x') :=
      product_fold_succ f _ _ _ _ j x'
    refine (product_congr _ _ _ (.eqRefl _) eq).eqTrans (Prf.eqTrans ?_ eq.eqSymm)
    exact (assoc p' F' S' H' _ _ _ hp hF).eqSymm.eqTrans (product_congr _ _ _ ih (.eqRefl _))

#print axioms assoc
#print axioms shuffle
#print axioms unit_square
#print axioms unit_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
