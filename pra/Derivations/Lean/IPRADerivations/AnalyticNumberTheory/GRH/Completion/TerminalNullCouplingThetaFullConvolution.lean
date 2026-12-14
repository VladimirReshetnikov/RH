import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicPrimeDivision

/-! # Reduction through all coefficients of the packed convolution

Pad both inputs through the full working width. High digits
vanish before multiplication, including for arbitrary input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthMonicPrimeReduction (primeWordAgreement subst_primeWordAgreement)
open HeckeColengthMonicPrimeDivision (monic_prime_division_agreement)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at
  pack_residue_vector_lt)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_agreement (q p F N A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (packResidueVector q F A)
      (packResidueVector p F (scalarVector p F one A)) := by
  unfold primeWordAgreement
  ipra_enter [_hj] with [hq,hp,hd] using [subst_packResidueVector,subst_scalarVector,dvd]
  ipra_scope j sh Δ shifting [q,p,F,A]
  ipra_cases (lt_or_le j F') as [lo,hi] with [hq,hp,hd]
  · have pos := Common.pos_of_one_le hp
    have raw := pack_residue_vector_at q' F' A' j hq lo
    have out := pack_residue_vector_at p' F' (scalarVector p' F' one A') j hp lo
    refine (congrAp2 remF raw (.eqRefl p')).eqTrans ?_
    exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hq) (eq_of_dvd' pos hd)).eqTrans
      ((rem_eq_of_eq_rem pos (project_at _ _ _ _ lo)).eqSymm.eqTrans out.eqSymm)
  · refine (congrAp2 remF (coef_high_zero hq (pack_residue_vector_lt _ _ _ hq) hi)
      (.eqRefl _)).eqTrans ?_
    exact (rem_zero _).eqTrans (coef_high_zero hp (pack_residue_vector_lt _ _ _ hp) hi).eqSymm

theorem agreement_at (q p N A B i : PTm n)
    (h : Γ ⊢[PRAAx] primeWordAgreement q p N A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (coef q A i) p ≐ coef p B i := by
  ipra_elim h at i with [hi] using [primeWordAgreement,coef,rem,quo,pw,subst_ap2]

theorem convolution_agreement (q p N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (ha : Γ ⊢[PRAAx] primeWordAgreement q p N A a)
    (hb : Γ ⊢[PRAAx] primeWordAgreement q p N B b) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (pmul q N A B) (pmul p N a b) := by
  unfold primeWordAgreement
  simp only [Syn.shift,subst_pmul]
  ipra_enter [hj] with [hq,hp,hd,ha,hb] using [subst_pmul,subst_primeWordAgreement,dvd]
  have pos := Common.pos_of_one_le hp
  refine (congrAp2 remF (pmul_coef _ _ _ _ hq hj) (.eqRefl _)).eqTrans ?_
  refine (Division.rem_rem_of_mul pos (Common.pos_of_one_le hq) (eq_of_dvd' pos hd)).eqTrans ?_
  refine Prf.eqTrans ?_ (pmul_coef _ _ _ _ hp hj).eqSymm
  refine rem_sum_congr convB convB _ _ _ pos ?_
  ipra_enter [hi] with [hp,hj,ha,hb] using [pack4,subst_primeWordAgreement]
  have pos := Common.pos_of_one_le hp
  refine (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqSymm)
  exact rem_mul_congr pos
    ((agreement_at _ _ _ _ _ _ ha (lt_of_le_of_lt (Common.le_of_lt_succ hi) hj)).eqTrans
      (rem_rem' _ pos).eqSymm)
    ((agreement_at _ _ _ _ _ _ hb (lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hj)).eqTrans
      (rem_rem' _ pos).eqSymm)

#print axioms packed_agreement
#print axioms agreement_at
#print axioms convolution_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
