import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMatrixHorner

/-!
# Constructing the full matrix tableau

The same Horner iteration supplies the initial coefficients, the
synthetic-division chain and the consecutive-difference triangle.
-/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open DividedDifferences (width subst_width)
open RationalBlockTriangular (subst_zeroMat)
open RationalCyclotomicLattice (action gap)
open RationalMatrixAlgebra
open RationalMatrixHorner
open RationalMatrixTraceAndProjectors (subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p U m H h x N i j r : PTm n}

private def prepared (A : PTm 2) (p U m H h x N : PTm n) :=
  prime p ⋏ le one N ⋏ integral A p m N x ⋏ integral nodes p m (N+N) (nodeData p U m H h)
ipra_subst prepared [subst_prime,subst_integral,subst_nodeData]

private theorem entry (t : PTm n) (s : Γ ⊢[PRAAx] prepared A p U m H h x N)
    (hi : Γ ⊢[PRAAx] le i N) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] integralRect p (term A nodes m N x (nodeData p U m H h) t i r) m m :=
  term_integral _ s.andE₁ hi hr s.andE₂.andE₁ s.andE₂.andE₂.andE₁ s.andE₂.andE₂.andE₂

private theorem start (A : PTm 2) (p U m H h x N : PTm n) :
    Γ ⊢[PRAAx] initial A (quotientBody A) x (packet p U m H h x N) N := by
  unfold initial
  ipra_enter [hi] using [subst_read,subst_packet,subst_inst2]
  exact (read_quotient _ _ _ _ _ _ _ _ _ _).eqTrans (quotient_initial _ _ _ _ _ hi)

private theorem remainder (s : Γ ⊢[PRAAx] prepared A p U m H h x N) (hr : Γ ⊢[PRAAx] lt r N) :
    let a := packet p U m H h x N
    Γ ⊢[PRAAx] synthetic p U m H h r (read (quotientBody A) a r zero)
      (read (dividedBody A) a r zero) (read (quotientBody A) a (succ r) zero) := by
  dsimp only
  ipra_rw [read_quotient,read_divided,read_quotient] using [subst_synthetic]
  refine .andI (.andI (entry _ s (zero_le _) (le_of_lt hr))
    (.andI (entry _ s (zero_le _) hr) (entry _ s (zero_le _) hr))) ?_
  ipra_rw [← nodes_at p U m H h r] using [subst_matEq,subst_matSub,subst_matMul]
  exact quotient_remainder _ _ _ _ _ hr

private theorem division (s : Γ ⊢[PRAAx] prepared A p U m H h x N) (hr : Γ ⊢[PRAAx] lt r N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let a := packet p U m H h x N
    Γ ⊢[PRAAx] synthetic p U m H h r (read (quotientBody A) a r (succ i))
      (read (quotientBody A) a (succ r) i) (read (quotientBody A) a (succ r) (succ i)) := by
  dsimp only
  ipra_rw [read_quotient,read_quotient,read_quotient] using [subst_synthetic]
  refine .andI (.andI (entry _ s (zero_le _) (le_of_lt hr))
    (.andI (entry _ s (zero_le _) hr) (entry _ s (zero_le _) hr))) ?_
  ipra_rw [← nodes_at p U m H h r] using [subst_matEq,subst_matSub,subst_matMul]
  exact quotient_next _ _ _ _ _ hi hr

private theorem build_row (s : Γ ⊢[PRAAx] prepared A p U m H h x N) (hr : Γ ⊢[PRAAx] lt r N) :
    let a := packet p U m H h x N
    Γ ⊢[PRAAx] quotientRow (quotientBody A) (dividedBody A) p U m H h a a N r := by
  refine .andI (remainder s hr) (.andI ?_ (.andI ?_ ?_))
  · ipra_rw [read_quotient] using [subst_integralRect]
    exact entry _ s (zero_le _) hr
  · ipra_rw [read_quotient] using [subst_matEq]
    exact quotient_terminal _ _ _ _ _ hr
  · ipra_enter [hi] with [s,hr] using [subst_synthetic,subst_read,subst_packet,subst_prepared]
    exact division s hr (le_of_lt hi)

private theorem build_quotients (s : Γ ⊢[PRAAx] prepared A p U m H h x N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let a := packet p U m H h x N
    Γ ⊢[PRAAx] quotients (quotientBody A) (dividedBody A) p U m H h a a N j := by
  dsimp only
  unfold quotients
  ipra_enter [hr] with [s,hj] using [subst_quotientRow,subst_packet,subst_prepared]
  exact build_row s (lt_of_le_of_lt (Common.le_of_lt_succ hr) hj)

private theorem difference (s : Γ ⊢[PRAAx] prepared A p U m H h x N)
    (hi : Γ ⊢[PRAAx] lt i N) (hr : Γ ⊢[PRAAx] lt (succ r) N) :
    let a := packet p U m H h x N
    Γ ⊢[PRAAx] consecutive p U m H h i (succ r)
      (read (dividedBody A) a r i) (read (dividedBody A) a r (succ i))
      (read (dividedBody A) a (succ r) i) := by
  dsimp only
  ipra_rw [read_divided,read_divided,read_divided] using [subst_consecutive]
  refine .andI (.andI (entry _ s (le_of_lt hi) (le_of_lt hr))
    (.andI (entry _ s hi (le_of_lt hr)) (entry _ s (le_of_lt hi) hr))) ?_
  unfold gap
  ipra_rw [← nodes_at p U m H h i,← nodes_at p U m H h (i+succ r)]
    using [subst_matEq,subst_matSub,subst_matMul]
  exact divided_next _ _ (commuting_nodes _ _ _ _ _ _ _) hi hr

private theorem build_difference_row (s : Γ ⊢[PRAAx] prepared A p U m H h x N)
    (hj : Γ ⊢[PRAAx] lt j N) (hr : Γ ⊢[PRAAx] lt r j) :
    Γ ⊢[PRAAx] differenceRow (dividedBody A) p U m H h (packet p U m H h x N) j r := by
  unfold differenceRow
  ipra_enter [hi] with [s,hj,hr] using
    [subst_consecutive,subst_read,subst_packet,subst_width,subst_prepared]
  exact difference s (lt_of_le_of_lt (le_trans (Common.le_of_lt_succ hi)
    (Common.monus_le_self _ _)) hj) (lt_of_le_of_lt hr hj)

private theorem build_differences (s : Γ ⊢[PRAAx] prepared A p U m H h x N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] differences (dividedBody A) p U m H h (packet p U m H h x N) j := by
  unfold differences
  ipra_enter [hr] with [s,hj] using [subst_differenceRow,subst_packet,subst_prepared]
  exact build_difference_row s hj hr

theorem build_tableau (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m H)
    (hh : Γ ⊢[PRAAx] le h H) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] integral A p m N x) :
    let z := packet p U m H h x N
    Γ ⊢[PRAAx] tableau A (quotientBody A) (dividedBody A) p U m H h x z z N := by
  have s : Γ ⊢[PRAAx] prepared A p U m H h x N :=
    .andI hp (.andI hN (.andI a (integral_nodes _ hp t hh)))
  have hj : Γ ⊢[PRAAx] lt (last A p U m H x N h) N := gaussMaxIdx_lt _ _ _ _ hN
  exact .andI (start _ _ _ _ _ _ _ _) (.andI (build_quotients s hj) (build_differences s hj))

#print axioms build_tableau

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMatrix
