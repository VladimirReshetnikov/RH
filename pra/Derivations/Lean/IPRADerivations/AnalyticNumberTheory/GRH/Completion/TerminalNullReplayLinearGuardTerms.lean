import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardEntry

/-! The masked transpose pairing has the correct multiplier in every summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open VectorJet (rowVector factors fixedRow fixed_row_at fixedColumn fixed_column_at)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector coordinateBody coordinate_body_at)
open TerminalJetResidueProducts (rem_sum_factor)
open private weightedTerm from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualColumn (p K F d U i J : PTm 1) (T : PTm 2) (C : PTm 3) :=
  weightedVector (dualWeight T p K d U J) (fixedColumn C i) (pw p K) F J (var 0 : PTm 1)

def duality (C : PTm 3) (p F S P R d U N i j x : PTm n) :=
  let q := pw p (succ P)
  let B := LiftSubst.coeff q F (LiftSubst.expanded p F S P R d U N i) j
  degreeWord d U j d ⟶ scalarVector q F (multiplicity d N i) B ≐
    scalarVector q F (multiplicity d U j) (inst3 C j i x)
ipra_subst duality [subst_degreeWord,subst_scalarVector,subst_multiplicity,subst_inst3,
  LiftSubst.subst_coeff,LiftSubst.subst_expanded]

theorem dual_summand (p F S P R d U N i K J : PTm 1) (T : PTm 2) (C : PTm 3) (x j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x))
    (hk : Γ ⊢[PRAAx] le (inst1 K x) (succ (inst1 P x)))
    (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ (inst1 d x)) (inst1 i x) (inst1 N x))
        (inst1 N x) ≐ inst1 d x)
    (eq : Γ ⊢[PRAAx] duality C (inst1 p x) (inst1 F x) (inst1 S x) (inst1 P x) (inst1 R x)
      (inst1 d x) (inst1 U x) (inst1 N x) (inst1 i x) j x) :
    let B := LiftSubst.matrix p F S P R d U N
    let q := pw (inst1 p x) (inst1 K x)
    Γ ⊢[PRAAx] rem (inst2 (coordinateBody (dualWeight T p K d U J) (fixedColumn C i)) j (pairT x l)) q ≐
      rem (multiplicity (inst1 d x) (inst1 N x) (inst1 i x) *
        inst2 (coordinateBody (factors T p K J) (fixedRow B i)) j (pairT x l)) q := by
  intro B q
  refine (congrAp2 remF (coordinate_body_at _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (congrMul (.eqRefl _) (coordinate_body_at _ _ _ _ _).eqSymm)
    (.eqRefl _))
  unfold weightedTerm B
  rw [dual_weight_at,fixed_column_at,fixed_row_at,LiftSubst.matrix_at]
  exact change_term _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (masked_entry _ _ _ _ _ _ _ _ _ _ _ _ _ hp hk hl degree eq)

def axis (p F S P R d U N i J : PTm 1) (C : PTm 3) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 J (Syn.shift x)) ⟶
    duality C (inst1 p (Syn.shift x)) (inst1 F (Syn.shift x))
      (inst1 S (Syn.shift x)) (inst1 P (Syn.shift x)) (inst1 R (Syn.shift x))
      (inst1 d (Syn.shift x)) (inst1 U (Syn.shift x)) (inst1 N (Syn.shift x))
      (inst1 i (Syn.shift x)) (var 0) (Syn.shift x))
ipra_subst axis [subst_duality,subst_inst1,Syn.subst_shift,Syn.shift_subst]

#print axioms dual_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
