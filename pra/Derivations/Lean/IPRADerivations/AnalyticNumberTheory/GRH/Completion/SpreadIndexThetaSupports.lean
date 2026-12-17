import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaTransport

/-! # Apply the selected change at the original support addresses

For each class read the common action from its first packet and
the varying supports from a rectangular address table. The support
estimate is taken after the selected change and before either sum. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalGraphColumns (changeTable subst_changeTable)
open RationalIntegralColumns (weightedTail subst_weightedTail)
open TerminalThetaPolynomial (shared supports subst_shared subst_supports subst_degree
  subst_actionBounds changed_projection degree)
open TerminalThetaProjection (classTable subst_classTable)
open TerminalThetaRows (changedClasses)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g L m P t c N k G X B r l : PTm n}

def supportTest (p a b g L m P t N G X B r l : PTm n) :=
  shared P t r ⋏ primaryAction p a g L m (cell P t zero) N G X ⋏
  weightedTail p b (changeTable (coefficients L m (supports P t X r) X r) B X r l (pred m))
    X zero l (pred m)

def supportTests (p a b g L m P c N G X B r l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    supportTest (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift g) (Syn.shift L)
      (Syn.shift m) (Syn.shift P) (var 0) (Syn.shift N) (Syn.shift G) (Syn.shift X)
      (Syn.shift B) (Syn.shift r) (Syn.shift l))

ipra_subst supportTest [subst_shared,subst_primaryAction,subst_cell,subst_weightedTail,
  subst_changeTable,subst_coefficients,subst_supports]
ipra_subst supportTests [subst_supportTest,Syn.subst_shift,Syn.shift_subst]

theorem projected_class (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] lt t c) (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] supportTest p a b g L m P t N G X B r l) :
    let A := algebraic L m P c N k G X r
    Γ ⊢[PRAAx] weightedTail p (multiply g (multiply a b))
      (changeTable (classTable A (pred m) N k G X t) B N r l (degree (pred m)))
      N zero l (degree (pred m)) := by
  refine changed_projection hp (shared_algebraic L m N G X ht hr src.andE₁) hr ?_ ?_
  · ipra_rw [selected_column L m P c N k G X r t zero ht hk hr] using [subst_actionBounds]
    exact primary_action hp hm src.andE₂.andE₁
  · ipra_rw [supports_algebraic L m N G X P ht hr] using [subst_weightedTail,subst_changeTable]
    exact src.andE₂.andE₂

theorem changed_classes (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] supportTests p a b g L m P c N G X B r l) :
    Γ ⊢[PRAAx] changedClasses p (multiply g (multiply a b))
      (algebraic L m P c N k G X r) (pred m) c N k G X B r l := by
  unfold changedClasses
  ipra_enter [ht] with [hp,hm,hk,hr] using [subst_prime,subst_weightedTail,subst_multiply,
    subst_changeTable,subst_classTable,subst_algebraic,subst_degree]
  exact projected_class hp hm ht hk hr (src.allOpen.wk.impE ht)

#print axioms projected_class
#print axioms changed_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
