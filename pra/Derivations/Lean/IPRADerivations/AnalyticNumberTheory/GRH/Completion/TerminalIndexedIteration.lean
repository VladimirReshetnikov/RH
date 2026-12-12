import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRatio

/-! A fixed intertwining identity controls every power. The second
identity clears only the first column. The denominator loss
does not recur when the matrix is iterated. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedIteration

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (ratio)
open TerminalIndexedAction (power start)
open TerminalIndexedLattice (walk)
open TerminalIndexedMatrix (same mul assoc compose symm trans refl lift lift_product)
open TerminalIndexedColumn (schema first restrict join)
open TerminalIndexedRatio (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clears (p m v B U : PTm n) :=
  first (diagonal (embed (ratio p v zero)) m m) (mul (lift B m) (lift U m) m) m

def stable (p F G m S a b B H : PTm n) :=
  same (mul (power F G m (ratio p a b) S) (lift B m) m) (mul (lift B m) (lift H m) m) m

def state (p F G m S a b v B H U j : PTm n) :=
  first (power F G m (clock p a b v j) (j*S)) (mul (lift B m) (lift (walk H U m j) m) m) m

ipra_subst clears
ipra_subst stable
ipra_subst state

private def check (p F G m S a b v B H U j : PTm n) :=
  schema (power F G m (clock p a b v j) (j*S)) (mul (lift B m) (lift (walk H U m j) m) m) m

private theorem check_eq (p F G m S a b v B H U j : PTm n) :
    formula (check p F G m S a b v B H U j) = state p F G m S a b v B H U j := rfl

private theorem product_step (A T V B H W R m : PTm n)
    (act : Γ ⊢[PRAAx] same (mul A B m) (mul B H m) m)
    (split : Γ ⊢[PRAAx] same (mul A T m) V m)
    (next : Γ ⊢[PRAAx] same R (mul H W m) m)
    (ih : Γ ⊢[PRAAx] first T (mul B W m) m) :
    Γ ⊢[PRAAx] first V (mul B R m) m := by
  have lower := join (restrict (symm split)) (TerminalIndexedColumn.compose A ih)
  have change := trans (symm (assoc A B W m)) (compose act (refl W m))
  have last := trans (assoc B H W m) (compose (refl B m) (symm next))
  exact join lower (restrict (trans change last))

private theorem step (p F G m S a b v B H U j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (act : Γ ⊢[PRAAx] stable p F G m S a b B H)
    (ih : Γ ⊢[PRAAx] state p F G m S a b v B H U j) :
    Γ ⊢[PRAAx] state p F G m S a b v B H U (succ j) := by
  unfold state
  have e : Γ ⊢[PRAAx] succ j*S ≐ S+j*S := by ipra_ring
  ipra_rw [e,TerminalIndexedLattice.advance H U m j]
  have step := TerminalIndexedPowers.add F G m (ratio p a b) (clock p a b v j)
    (clock p a b v (succ j)) S (j*S) hm len hf (TerminalIndexedRatio.step p a b v j hp)
  exact product_step (power F G m (ratio p a b) S) (power F G m (clock p a b v j) (j*S))
    (power F G m (clock p a b v (succ j)) (S+j*S)) (lift B m) (lift H m)
    (lift (walk H U m j) m) (lift (RationalMatrixProductDeterminant.product H (walk H U m j) m) m)
    m act step (lift_product H (walk H U m j) m) ih

theorem iterate (p F G m S a b v B H U j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (base : Γ ⊢[PRAAx] clears p m v B U) (act : Γ ⊢[PRAAx] stable p F G m S a b B H) :
    Γ ⊢[PRAAx] state p F G m S a b v B H U j := by
  let C := check (Syn.shift p) (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift S)
    (Syn.shift a) (Syn.shift b) (Syn.shift v) (Syn.shift B) (Syn.shift H) (Syn.shift U) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula C) := by
    apply Foundations.BoundedSyntaxInduction.induction C
    · simp only [C,check_eq,subst_state,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold state
      ipra_rw [TerminalIndexedLattice.start H U m,TerminalIndexedRatio.start p a b v,zero_mul S]
      exact join (restrict (start F G m (ratio p v zero) hm)) base
    · simp only [C,check_eq,subst_state,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,hm,len,hf,act] using [Fermat.subst_prime,subst_length,subst_rowShape]
      exact step _ _ _ _ _ _ _ _ _ _ _ _ hp hm len hf act ih
  simp only [C,check_eq] at all
  ipra_elim all at j using [subst_state]

#print axioms iterate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedIteration
