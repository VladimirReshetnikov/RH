import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegral
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNumeratorReading

/-! A dual basis criterion for the reverse coordinate map.

For every row of p²G, use a lift of the corresponding trace-dual
vector modulo p². Its split coordinates are recorded as a column
of R. The readback below is the equality between a row evaluation
on an integral column and the split trace pairing modulo p².
The readback and the existence of the dual lifts are inputs. The
integrality of G on the congruence preimage follows from them. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDualChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborCongruence (Split accepts subst_accepts)
open SpreadNeighborIntegral (column subst_column lattice subst_lattice integral subst_integral
  integer subst_integer integralRow coordinates)
open SpreadNeighborNumerator (reads subst_reads)
open SpreadNeighborPairing (pairing subst_pairing vanishes)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def congruent (q D r : PTm n) :=
  Fm.ex (reads (Syn.shift q) (Syn.shift D) (fstT (var 0)) (sndT (var 0)) (Syn.shift r))

def entries (D : Split) (p i f N y G R X t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    congruent (cell (rightMap (Syn.shift G) (Syn.shift X)
      (Syn.shift N) (Syn.shift N) (Syn.shift N)) (Syn.shift t) (var 0))
      (Syn.shift p*Syn.shift p) (pairing D (Syn.shift i) (Syn.shift f) (column (Syn.shift R) (Syn.shift y) (Syn.shift t))
        (column (Syn.shift X) (Syn.shift y) (var 0))))

def evaluation (D : Split) (p i f N y G R X : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ entries D (Syn.shift p) (Syn.shift i) (Syn.shift f)
    (Syn.shift N) (Syn.shift y) (Syn.shift G) (Syn.shift R) (Syn.shift X) (var 0))

def dual (D : Split) (p i f N x y G R : PTm n) :=
  lattice D p i f N x y R ⋏ Fm.all (integral (var 0) (Syn.shift N) ⟶
    evaluation D (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift N)
      (Syn.shift y) (Syn.shift G) (Syn.shift R) (var 0))

ipra_subst congruent [Syn.subst_shift,Syn.shift_subst,subst_reads]
ipra_subst entries [Syn.subst_shift,Syn.shift_subst,subst_congruent,subst_cell,
  subst_pairing,subst_column,subst_rightMap]
ipra_subst evaluation [Syn.subst_shift,Syn.shift_subst,subst_entries]
ipra_subst dual [Syn.subst_shift,Syn.shift_subst,subst_lattice,subst_integral,subst_evaluation]

theorem integer_of_zero {q d r : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] congruent q d r) (z : Γ ⊢[PRAAx] rem r d ≐ zero) :
    Γ ⊢[PRAAx] integer q := by
  ipra_obtain e := h with [hd,z] using [subst_integer,subst_reads]
  exact SpreadNeighborNumerator.integral hd e z

variable {D : Split} {p i f N x y G R X t : PTm n}

theorem row (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] lattice D p i f N x y R) (b : Γ ⊢[PRAAx] lattice D p i f N x y X)
    (h : Γ ⊢[PRAAx] entries D p i f N y G R X t) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] integralRow (rightMap G X N N N) N t := by
  have v : Γ ⊢[PRAAx] accepts D p i f x (column R y t) := by
    have r := a.andE₂
    ipra_elim r at t with [ht] using [subst_accepts,subst_column]
  ipra_enter [hk] with [hp,v] using [Fermat.subst_prime,subst_accepts,subst_column,
    subst_integer,subst_cell,subst_rightMap]
  exact integer_of_zero (le_trans Common.one_le_two (two_square hp.andE₁))
    (h.allOpen.wk.impE hk) (vanishes hp v (b.andE₂.allOpen.wk.impE hk))

theorem matrix (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] lattice D p i f N x y R) (b : Γ ⊢[PRAAx] lattice D p i f N x y X)
    (h : Γ ⊢[PRAAx] evaluation D p i f N y G R X) :
    Γ ⊢[PRAAx] integral (rightMap G X N N N) N := by
  ipra_enter [ht] with [hp,a,b] using [Fermat.subst_prime,subst_lattice,subst_rightMap,
    SpreadNeighborIntegral.subst_integralRow]
  exact row hp a b (h.allOpen.wk.impE ht) ht

theorem inverse_integral (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] dual D p i f N x y G R) :
    Γ ⊢[PRAAx] coordinates D p i f N x y G := by
  have a := h.andE₁
  ipra_enter [hx] with [hp,a] using [Fermat.subst_prime,subst_lattice,subst_integral,subst_rightMap]
  exact matrix hp a hx (h.andE₂.allOpen.wk.impE hx.andE₁)

#print axioms inverse_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDualChart
