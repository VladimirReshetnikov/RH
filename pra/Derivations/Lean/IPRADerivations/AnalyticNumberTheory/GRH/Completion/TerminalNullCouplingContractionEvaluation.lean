import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingContractionFunction

/-! Sum the evaluated matrix rows in the opposite order. Only words of degree `d`
survive projection, so evaluation needs room for `d` factors regardless of the number of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluation_contraction (p F S H M d N U : PTm 1) (R : PTm 3) (J W x t l z : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (hW : Γ ⊢[PRAAx] lt (pw (succ (inst1 d x)) (inst1 N x) * inst1 d x) W) :
    let q := pw (inst1 p x) (succ (inst1 H x))
    let B := matrix p F S H M d N U
    let X := assignment q (inst1 F x) (inst1 M x) (inst1 d x) (inst1 N x) z (inst1 U x)
    Γ ⊢[PRAAx] rem (VectorGrid.value (contractionFunction d U R B) W (pairT J (pairT (pairT x t) l)) z) q ≐
      entry (readSource p F S H d U R J x t X) l := by
  intro q B X
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ (inst1 H x))
  unfold contractionFunction readSource
  ipra_rw [VectorGrid.evaluate_columns,weighted_vector_at _ _ _ _ _ _ _ hl]
  refine rem_sum_congr _ _ _ _ _ pos ?_
  unfold X q
  ipra_enter [_hj] with [hp,hl,hW,pos] using [subst_pairT,subst_inst1,subst_prime,subst_assignment,pw]
  ipra_scope j sh Δ shifting [x,t,l,W,z]
  refine (rem_of_eq (VectorGrid.row_term _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (rem_of_eq (coordinate_body_at _ _ _ _ _).eqSymm)
  ipra_cases (ReplayLinear.weight_split (inst1 d x') (inst1 U x') j) as [live,off]
    with [hp,hl,hW,pos]
  · have width := lt_congr (congrMul (.eqRefl _) live.andE₁.andE₂.eqSymm) (.eqRefl _) hW
    have e := eval_packed p F S H M d N U x' t' j W' l' z' hp hl width
    have ev := (rem_eq_of_eq_rem pos e.eqSymm).eqSymm
    refine rem_mul_congr pos (rem_of_eq ?_) ?_
    · exact (read_weight_at _ _ _ _ _ _ _).eqTrans (read_weight_at _ _ _ _ _ _ _).eqSymm
    · exact ev.eqTrans (rem_of_eq (entry_congr (read_image_at _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)))
  · have vanish := LiftDual.projected_other _ _ _ (inst3 R j t' x') off.andE₁
    refine rem_of_eq ?_
    exact (mul_eq_zero_of_left ((read_weight_at _ _ _ _ _ _ _).eqTrans vanish)).eqTrans
      (mul_eq_zero_of_left ((read_weight_at _ _ _ _ _ _ _).eqTrans vanish)).eqSymm

#print axioms evaluation_contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
