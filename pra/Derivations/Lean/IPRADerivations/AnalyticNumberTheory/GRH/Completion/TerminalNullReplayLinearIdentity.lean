import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearSum

/-! Identify the entire linear assignment with the charged replay at the powered input. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume)
open VectorGrid (read_row read_column)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LiftSubst (assignment subst_assignment)
open MinorSubst (slotSite slotHeight slotOrdinal subst_slotSite subst_slotHeight subst_slotOrdinal)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Primes (prime)
open Fermat (subst_prime)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at carryDotSum)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def goalValue (p F S H Y C X Q b m d z : PTm n) :=
  let q := pw p (succ H)
  let u := input q F X (volume Q b m) d z
  ReplaySource.charged q F C b Q (ReplaySource.assignment p F S H Y u Q b m)
ipra_subst goalValue [ReplaySource.subst_charged,ReplaySource.subst_assignment]

theorem goal_at (p F S H Y C X Q b m d z i l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b))
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (entry (goalValue p F S H Y C X Q b m d z) i) l ≐
      rem (ReplaySource.charge C b i * ap2 (sumF dotBody) m (args p F S H Y X Q b m i d z l)) q := by
  intro q
  let u := input q F X (volume Q b m) d z
  have e := ReplaySource.assignment_at p F S H Y u Q b m i hi
  have h := (entry_congr e (.eqRefl l)).eqTrans (replay_dot p F S H Y X Q b m i d z l hp hl)
  refine (entry_congr (ReplaySource.charge_at q F C b Q _ i hi) (.eqRefl _)).eqTrans ?_
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)
  exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos h)

theorem assignment_eq (p F S H Y C X Q b m d z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] assignment (pw p (succ H)) F (coefficients p F S H Y C X Q b m)
      d (volume Q b m) z (slotCount Q b) ≐ goalValue p F S H Y C X Q b m d z := by
  refine packed_vectors_eq_of_entries (slotCount Q b) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,hF] using [subst_prime,subst_entry,subst_assignment,subst_goalValue,
    subst_volume,subst_coefficients,subst_slotCount]
  ipra_scope i sh Δ shifting [p,F,S,H,Y,C,X,Q,b,m,d,z]
  let q := pw p' (succ H')
  let A := coefficients p' F' S' H' Y' C' X' Q' b' m'
  let u := input q F' X' (volume Q' b' m') d' z'
  let w := ReplaySource.assignment p' F' S' H' Y' u Q' b' m'
  have lhs := LiftSubst.point_at q F' A d' (volume Q' b' m') z' (slotCount Q' b') i hi
  have rhs := ReplaySource.charge_at q F' C' b' Q' w i hi
  refine lhs.eqTrans (Prf.eqTrans ?_ rhs.eqSymm)
  refine packed_vectors_eq_of_entries F' _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  dsimp only [A,q,w,u] at lhs rhs ⊢
  ipra_enter [hl] with [hp,hF,hi,lhs,rhs] using [subst_prime,subst_entry,subst_slotCount,
    subst_assignment,subst_scalarVector,subst_volume,subst_coefficients,ReplaySource.subst_charge,
    ReplaySource.subst_assignment,subst_input,LiftSubst.subst_eval,LiftSubst.subst_linear]
  refine (entry_congr lhs.eqSymm (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (entry_congr rhs (.eqRefl _)))
  exact (assignment_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hi hl).eqTrans
    (goal_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi hl).eqSymm

#print axioms goal_at
#print axioms assignment_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
