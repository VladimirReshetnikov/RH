import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Slice

/-!
# The univariate problem at a given stage

Each row of D stores a polynomial, its original point, and the
prescribed exponent. Assemble the slices, original coordinates
and current costs into a family for simultaneous specialization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicAverage (old subst_admissible)
open CyclotomicPowers (powers)
open RationalCyclotomicLattice (action subst_action subst_localValue)
open RationalMatrixHorner (subst_integral subst_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N R t K M r L k : PTm n}

def polynomial (D k : PTm n) := fstT (entry D k)
def original (D k : PTm n) := fstT (sndT (entry D k))
def exponent (D k : PTm n) := sndT (sndT (entry D k))
ipra_subst polynomial [subst_entry]
ipra_subst original [subst_entry]
ipra_subst exponent [subst_entry]

def family (p U m H D s d N K M r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valid (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (polynomial (Syn.shift D) (var 0)) (original (Syn.shift D) (var 0))
      (Syn.shift s) (Syn.shift d) (Syn.shift N) (Syn.shift r) (Syn.shift L) ⋏
    le one (exponent (Syn.shift D) (var 0)) ⋏ le (exponent (Syn.shift D) (var 0)) (Syn.shift M))
ipra_subst family [subst_valid,subst_polynomial,subst_original,subst_exponent,Syn.subst_shift,Syn.shift_subst]

theorem family_at (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valid p U m H (polynomial D k) (original D k) s d N r L ⋏
      le one (exponent D k) ⋏ le (exponent D k) M := by
  ipra_elim a at k with [hk] using [family,subst_valid,subst_polynomial,subst_original,subst_exponent]

def args (p U m H D s d N R t : PTm n) :=
  pairT (pairT (pairT p U) (pairT m H)) (pairT (pairT (pairT D s) (pairT d N)) (pairT R t))
ipra_subst args

def slices : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  let D := fstT (fstT b)
  row (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (polynomial D (var 0)) (original D (var 0)) (sndT (fstT b))
    (fstT (sndT b)) (sndT (sndT b)) (fstT c) (exponent D (var 0)) (sndT c)

def costs : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  let D := fstT (fstT b)
  target (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (polynomial D (var 0)) (original D (var 0)) (sndT (fstT b))
    (fstT (sndT b)) (fstT c) (exponent D (var 0)) (sndT c)

def originals : PTm 2 :=
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  entry (original (fstT (fstT b)) (var 0)) (coordinate (sndT (fstT b)) (sndT c))

def exponents : PTm 2 :=
  exponent (fstT (fstT (fstT (sndT (var 1))))) (var 0)

theorem slices_at (p U m H D s d N R t k : PTm n) :
    Γ ⊢[PRAAx] inst2 slices k (args p U m H D s d N R t) ≐
      row p U m H (polynomial D k) (original D k) s d N R (exponent D k) t := by
  ipra_eval [slices,args,subst_row,subst_polynomial,subst_original,subst_exponent]

theorem costs_at (p U m H D s d N R t k : PTm n) :
    Γ ⊢[PRAAx] inst2 costs k (args p U m H D s d N R t) ≐
      target p U m H (polynomial D k) (original D k) s d R (exponent D k) t := by
  ipra_eval [costs,args,subst_target,subst_polynomial,subst_original,subst_exponent]

theorem originals_at (p U m H D s d N R t k : PTm n) :
    Γ ⊢[PRAAx] inst2 originals k (args p U m H D s d N R t) ≐
      entry (original D k) (coordinate s t) := by
  ipra_eval [originals,args,subst_entry,subst_original,subst_coordinate]

theorem exponents_at (p U m H D s d N R t k : PTm n) :
    Γ ⊢[PRAAx] inst2 exponents k (args p U m H D s d N R t) ≐ exponent D k := by
  ipra_eval [exponents,args,subst_exponent]

def total (p U m H D s d N K R t : PTm n) := valSum costs K (args p U m H D s d N R t)
ipra_subst total [subst_valSum,subst_args]

theorem old_family (R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] old slices originals costs p U m H N (args p U m H D s d N R t) K r L := by
  unfold old
  ipra_enter [hk] with [hp,u,hN,a,ht] using [subst_prime,subst_action,subst_family,subst_integral,
    subst_admissible,subst_valLE,subst_localValue,subst_point,subst_inst2,subst_args]
  ipra_rw [slices_at,originals_at,costs_at] using [subst_integral,subst_admissible,subst_valLE,
    subst_localValue,subst_point]
  exact old_slice _ _ hp u hN (family_at a hk).andE₁ ht

theorem family_powers (R t : PTm n) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L) :
    Γ ⊢[PRAAx] powers exponents (args p U m H D s d N R t) K M := by
  unfold powers
  ipra_enter [hk] with [a] using [subst_family,subst_inst2,subst_args]
  ipra_rw [exponents_at]
  exact (family_at a hk).andE₂

#print axioms family_at
#print axioms slices_at
#print axioms costs_at
#print axioms originals_at
#print axioms exponents_at
#print axioms old_family
#print axioms family_powers

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
