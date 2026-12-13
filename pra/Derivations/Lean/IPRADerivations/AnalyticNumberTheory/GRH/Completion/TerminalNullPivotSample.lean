import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomial

/-! Read a coefficient directly from a weighted sum of spaced powers in the lifted algebra. No evaluation outside the degree bound is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def spaced (f : PTm 2) (F W L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ coordinateVector (Syn.shift F) (Syn.shift W*var 0))
ipra_subst spaced [Syn.subst_shift,Syn.shift_subst]

theorem spaced_at (f : PTm 2) (F W L x j : PTm n) (hf : Γ ⊢[PRAAx] spaced f F W L x)
    (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] inst2 f j x ≐ coordinateVector F (W*j) := by
  ipra_elim hf at j with [hj] using [spaced,subst_coordinateVector]

theorem spaced_read (w f : PTm 2) (q F W L x j : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F L x) (W*j) ≐ rem (inst2 w j x) q := by
  have bound := lt_of_lt_of_le (Order.mul_lt_mul_left hw hj) fit
  have at_j := (entry_congr (spaced_at f _ _ _ _ _ hf hj) (.eqRefl _)).eqTrans
    ((coordinate_vector_at F (W*j) (W*j) bound).eqTrans (eqb_of_eq (.eqRefl _)))
  refine (weighted_vector_at w f q F L x _ bound).eqTrans
    ((weighted_coordinate_single w f q L x _ j hj ?_).eqTrans
      (congrAp2 remF ((congrMul (.eqRefl _) at_j).eqTrans (Common.mul_one_right _)) (.eqRefl _)))
  ipra_enter [hi,ne] with [hf,hw,bound] using [subst_spaced]
  refine (entry_congr (spaced_at f _ _ _ _ _ hf hi) (.eqRefl _)).eqTrans
    ((coordinate_vector_at _ _ _ bound).eqTrans (eqb_of_ne (.impI ?_)))
  exact ne.wk.impE (Common.mul_cancel_eq (Common.pos_of_one_le hw.wk) Prf.hyp0.eqSymm)

theorem pivot_location (B P N L s : PTm n) (h : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hs : Γ ⊢[PRAAx] lt s N) :
    Γ ⊢[PRAAx] lt (entry P s) L := by
  ipra_elim h.andE₁ at s with [hs] using [pivotsBelow]

theorem spaced_pivot (w f : PTm 2) (q F W L x A B P N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W) (fit : Γ ⊢[PRAAx] le (W*L) F)
    (hf : Γ ⊢[PRAAx] spaced f F W L x) (table : Γ ⊢[PRAAx] pivotIdentity B P N L)
    (hi : Γ ⊢[PRAAx] lt i N) (live : Γ ⊢[PRAAx] neg (rem (entry A i) q ≐ zero)) :
    let s := lastResidue q A N
    let j := entry P s
    (Γ ⊢[PRAAx] inst2 w j x ≐ comboCoefficient q A B N j) →
    (Γ ⊢[PRAAx] lt (W*j) F ⋏ neg (rem (entry (weightedVector w f q F L x) (W*j)) q ≐ zero)) := by
  intro s j read
  have active := last_residue q A N i hi live
  have hj := pivot_location B P N L s table active.andE₁
  have hv := read.eqTrans (pivot_column q A B P N L table active.andE₁)
  have h := spaced_read w f q F W L x j hw fit hf hj
  have reduce := Division.rem_idempotent (x := entry A s) (Common.pos_of_one_le hq)
  have eq := h.eqTrans ((congrAp2 remF hv (.eqRefl _)).eqTrans reduce)
  refine .andI (lt_of_lt_of_le (Order.mul_lt_mul_left hw hj) fit) (.impI ?_)
  exact active.andE₂.andE₁.wk.impE
    (((congrAp2 remF eq (.eqRefl _)).eqTrans reduce).wk.eqSymm.eqTrans Prf.hyp0)

#print axioms spaced_at
#print axioms spaced_read
#print axioms pivot_location
#print axioms spaced_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
