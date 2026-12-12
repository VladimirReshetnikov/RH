import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedAnnihilator

/-! Direct recurrence for the original determinant in the monic
algebra. The element X is already a column of coefficient rows.
There is no requirement that local changes of lattice or their
determinant quotients be represented in that algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedSingle

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalIndexedAnnihilator (scaled)
open TerminalIndexedCompanion (companion integral_companion unit integral_unit)
open TerminalIndexedOrbit (basis vector)
open TerminalIndexedRelation (relation initial)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalIndex (repetitions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def loss (p F m X S : PTm n) (e : ZT n) :=
  TerminalIndexedClearing.loss p (rows F m) X m S e.pos e.neg

def test (p F m X S C : PTm n) (e : ZT n) :=
  coefficients p F m ⋏ coefficients p C m ⋏ relation p (rows F m) X m S e.pos e.neg zero C

theorem subst_loss {k : ℕ} (σ : Fin n → PTm k) (p F m X S : PTm n) (e : ZT n) :
    Syn.subst σ (loss p F m X S e) = loss (Syn.subst σ p) (Syn.subst σ F) (Syn.subst σ m)
      (Syn.subst σ X) (Syn.subst σ S) (e.subst σ) := by
  simp only [loss,TerminalIndexedClearing.subst_loss,subst_rows,ZT.subst]

theorem all_powers (p F m X S C : PTm n) (e : ZT n) (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m X S C e) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p
      (vector p (rows F m) X m S e.pos e.neg (loss p F m X S e) j) m := by
  let f := rows F m
  let v := loss p F m X S e
  let B := basis p f X m S e.pos e.neg v
  have len := sequence_length (Γ := Γ) TerminalCrossScalar.body m F
  have hf := shaped (Γ := Γ) F m
  have ib := TerminalIndexedClearing.integral p f X m S e.pos e.neg hp len hf
  exact TerminalIndexedBasis.all_powers p f X m S e.pos e.neg v B (companion C m) (unit m) j
    hp hm len hf ib (integral_companion p C m hp h.andE₂.andE₁) (integral_unit p m hp)
    (initial p f X m S e.pos e.neg v) (scaled p f X m S e.pos e.neg v C hp len hf h.andE₂.andE₂)

private def checked (p F m X S v a b : PTm n) :=
  TerminalLocalCompanion.rows p (vector p (rows F m) X m S a b v (succ (m*v))) m
ipra_subst checked [TerminalLocalCompanion.subst_rows]

theorem index (p F m X S C v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m X S C e) (eq : Γ ⊢[PRAAx] v ≐ loss p F m X S e) :
    Γ ⊢[PRAAx] TerminalLocalIndex.test p F X m S v e := by
  refine .andI h.andE₁ ?_
  change Γ ⊢[PRAAx] checked p F m X S v e.pos e.neg
  ipra_rw [eq]
  exact all_powers p F m X S C e (repetitions m (loss p F m X S e)) hp hm h

#print axioms all_powers
#print axioms index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedSingle
