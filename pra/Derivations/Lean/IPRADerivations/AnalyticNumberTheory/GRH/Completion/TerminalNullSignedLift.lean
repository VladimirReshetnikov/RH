import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCongruence

/-! An integer lift may be negative. Multiply it by the signed
numerator before summing over the coded row. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedRow (f : ZB) : ZB :=
  let a := numeratorOf (entry (fstT (var 1)) (var 0))
  let b := f.val (var 0) (sndT (var 1))
  ⟨a.pos*b.pos + a.neg*b.neg,a.pos*b.neg + a.neg*b.pos⟩

def liftedCoordinate (f : ZB) (N R x : PTm n) :=
  (liftedRow f).sum N (pairT R x)

theorem lifted_row_at (f : ZB) (R x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((liftedRow f).val i (pairT R x)) (numeratorOf (entry R i) * f.val i x) := by
  simp only [ZB.val]
  unfold inst2
  simp only [liftedRow,numeratorOf,ZB.val,PTm.subst_mul,PTm.subst_add,subst_fstT,subst_sndT,
    subst_entry,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_entry,subst_inst2]
  exact .eqRefl _

theorem signed_dvd_mul (q : PTm n) (a b : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] dvd q (zabs b)) : Γ ⊢[PRAAx] dvd q (zabs (a*b)) :=
  dvd_congr (Foundations.GapDecision.zabs_mul _ _).eqSymm
    (dvd_congr (mul_comm _ _) (dvd_mul' (Common.pos_of_one_le hq) (zabs a) h))

#print axioms lifted_row_at
#print axioms signed_dvd_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
