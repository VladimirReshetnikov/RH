import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaStored

/-! # Read the two intervals of the algebraic table

Only test the addresses used in each interval. The first auxiliary
column is the cutoff itself, including when the selected part is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open TerminalThetaPolynomial (subst_packetBounds)
open TerminalThetaRows (packetBand packetRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g L m P c N k G X r : PTm n}

def primaryRow (p a b g L m P t N G X r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    primaryBounds (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift g)
      (Syn.shift L) (Syn.shift m) (cell (Syn.shift P) (Syn.shift t) (var 0))
      (Syn.shift N) (Syn.shift G) (Syn.shift X))

def primaryBand (p a b g L m P c N G X r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    primaryRow (Syn.shift p) (Syn.shift a) (Syn.shift b) (Syn.shift g)
      (Syn.shift L) (Syn.shift m) (Syn.shift P) (var 0) (Syn.shift N)
      (Syn.shift G) (Syn.shift X) (Syn.shift r))

def auxiliaryRow (p a g L m P t N k G r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ le (Syn.shift r) (var 0) ⟶
    auxiliaryBounds (Syn.shift p) (Syn.shift a) (Syn.shift g)
      (Syn.shift L) (Syn.shift m) (cell (Syn.shift P) (Syn.shift t) (var 0))
      (Syn.shift N) (Syn.shift G))

def auxiliaryBand (p a g L m P c N k G r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    auxiliaryRow (Syn.shift p) (Syn.shift a) (Syn.shift g) (Syn.shift L) (Syn.shift m)
      (Syn.shift P) (var 0) (Syn.shift N) (Syn.shift k) (Syn.shift G) (Syn.shift r))

ipra_subst primaryRow [subst_primaryBounds,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst primaryBand [subst_primaryRow,Syn.subst_shift,Syn.shift_subst]
ipra_subst auxiliaryRow [subst_auxiliaryBounds,subst_cell,Syn.subst_shift,Syn.shift_subst]
ipra_subst auxiliaryBand [subst_auxiliaryRow,Syn.subst_shift,Syn.shift_subst]

theorem selected_prefix {l : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l r) (hr : Γ ⊢[PRAAx] le r k) (src : Γ ⊢[PRAAx] primaryBand p a b g L m P c N G X l) :
    Γ ⊢[PRAAx] packetBand p a b g (algebraic L m P c N k G X r) (pred m) c N G X zero l := by
  unfold packetBand packetRow
  ipra_enter [ht,hj,_low] with [hp,hm,hl,hr,src] using [subst_prime,subst_packetBounds,
    subst_cell,subst_algebraic,subst_primaryBand]
  ipra_specialize src at (var 1) as row with [ht] using [primaryBand,subst_primaryRow]
  ipra_rw [selected_column _ _ _ _ _ _ _ _ _ _ _ ht (lt_of_lt_of_le hj hl) hr] using [subst_packetBounds]
  apply primary_packet hp hm
  ipra_elim row at (var 0) with [hj] using [primaryRow,subst_primaryBounds,subst_cell]

theorem selected_packets (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hr : Γ ⊢[PRAAx] le r k) (src : Γ ⊢[PRAAx] primaryBand p a b g L m P c N G X r) :
    Γ ⊢[PRAAx] packetBand p a b g (algebraic L m P c N k G X r) (pred m) c N G X zero r :=
  selected_prefix hp hm (le_refl r) hr src

theorem auxiliary_packets (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] auxiliaryBand p a g L m P c N k G r) :
    Γ ⊢[PRAAx] packetBand p a scalarOne g (algebraic L m P c N k G X r) (pred m) c N G X r k := by
  unfold packetBand packetRow
  ipra_enter [ht,hj,low] with [hp,hm,src] using [subst_prime,subst_packetBounds,
    subst_cell,subst_algebraic,subst_scalarOne,subst_auxiliaryBand]
  ipra_specialize src at (var 1) as row with [ht] using [auxiliaryBand,subst_auxiliaryRow]
  ipra_rw [auxiliary_column _ _ _ _ _ _ _ _ _ _ _ ht hj low] using [subst_packetBounds]
  apply auxiliary_packet _ hp hm
  ipra_elim row at (var 0) with [hj,low] using [auxiliaryRow,subst_auxiliaryBounds,subst_cell]

#print axioms selected_prefix
#print axioms selected_packets
#print axioms auxiliary_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
