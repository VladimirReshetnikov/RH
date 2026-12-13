import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftGrade

/-! Compute the pairing on the replayed rows at the chosen site
and its prescribed partner. No exponent table is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairingInput (p F S H m J N U M K A B E r s a h i g j l : PTm n) :=
  let V := replayRows p F S H m J U M K A B E N r
  let t := entry (entry A a) s
  entry (liftPairing p F S H (entry E a) (V s (succ h)) (V t (succ g)) i j m) l
ipra_subst pairingInput

def pairingGrade (p F S m J N U M K A B E r s a h i g j b D I : PTm n) :=
  let q := pw p (entry E a)
  let t := entry (entry A a) s
  q * directionGrade p F S m J N U M K A B E r s t h i b D I +
    directionGrade p F S m J N U M K A B E r t s g j b D I
ipra_subst pairingGrade

theorem replay_pairing_input (p F S H m J N U M K A B E r s a h i g j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hh : Γ ⊢[PRAAx] lt h N) (hi : Γ ⊢[PRAAx] lt i (succ h))
    (hg : Γ ⊢[PRAAx] lt g N) (hl : Γ ⊢[PRAAx] lt l F) :
    let C := heightPoint N h i (pw p (entry E a))
    let t := entry (entry A a) s
    let V := replayTable p F S H m J U M K A B E N r
    Γ ⊢[PRAAx] pairingInput p F S H m J N U M K A B E r s a h i g j l ≐
      entry (outerCoefficient p F S H C (V s) (entry (V t) (succ g)) N j m) l := by
  intro C t V
  refine Prf.eqTrans ?_ (height_point_contraction p F S H (entry E a)
    (V s) (entry (V t) (succ g)) N h i j m l hp hh hi hl).eqSymm
  have x := replay_table_at p F S H m J U M K A B E N r s (succ h) hh
  have y := replay_table_at p F S H m J U M K A B E N r t (succ g) hg
  dsimp only [pairingInput,V,t] at *
  ipra_rw [x,y] using [subst_entry,subst_liftPairing]

#print axioms replay_pairing_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
