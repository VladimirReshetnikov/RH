import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Isolation

/-!
# Univariate slices of sparse multivariate matrix polynomials

P is a sequence of K pairs (coefficient, exponent vector). Only
the indicated s coordinates of each exponent vector are used.
The slice at coordinate k is a dense list of N matrix coefficients
for right Horner evaluation. Its value is unchanged by substituting
a point agreeing off k, provided its k-th entry commutes with the
later entries.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (agrees sum_agrees)
open RationalCyclicAction (subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m P X Y K N s k i : PTm n}

def data (m P X s k : PTm n) := pairT (pairT m P) (pairT X (pairT s k))
ipra_subst data

def coefficient (P i : PTm n) := fstT (entry P i)
def exponents (P i : PTm n) := sndT (entry P i)
ipra_subst coefficient [subst_entry]
ipra_subst exponents [subst_entry]

def term (m P X s k i : PTm n) := monomial m (coefficient P i) (exponents P i) X k s
ipra_subst term [subst_monomial,subst_coefficient,subst_exponents]

def terms : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  term (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0)

def degrees : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  entry (exponents (sndT a) (var 0)) (sndT (sndT b))

theorem terms_at (m P X s k i : PTm n) :
    Γ ⊢[PRAAx] inst2 terms i (data m P X s k) ≐ term m P X s k i := by
  ipra_eval [terms,data,subst_term]

theorem degrees_at (m P X s k i : PTm n) :
    Γ ⊢[PRAAx] inst2 degrees i (data m P X s k) ≐ entry (exponents P i) k := by
  ipra_eval [degrees,data,subst_exponents,subst_entry]

def value (m P X s K : PTm n) := matSum terms K (data m P X s s) m
ipra_subst value [subst_matSum,subst_data]

def slice (m P X s K N k : PTm n) := Sparse.collect terms degrees m N (data m P X s k) K
ipra_subst slice [Sparse.subst_collect,subst_data]

def boundedRow (E s N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (entry (Syn.shift E) (var 0)) (Syn.shift N))
ipra_subst boundedRow [subst_entry,Syn.subst_shift,Syn.shift_subst]

def bounded (P s K N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    boundedRow (exponents (Syn.shift P) (var 0)) (Syn.shift s) (Syn.shift N))
ipra_subst bounded [subst_boundedRow,subst_exponents,Syn.subst_shift,Syn.shift_subst]

theorem bounded_at (b : Γ ⊢[PRAAx] bounded P s K N) (hi : Γ ⊢[PRAAx] lt i K)
    (hk : Γ ⊢[PRAAx] lt k s) : Γ ⊢[PRAAx] lt (entry (exponents P i) k) N := by
  ipra_specialize b at i as h with [hi] using [bounded,subst_boundedRow,subst_exponents]
  ipra_elim h at k with [hk] using [boundedRow,subst_entry]

private theorem slice_bound (m X : PTm n) (b : Γ ⊢[PRAAx] bounded P s K N)
    (hk : Γ ⊢[PRAAx] lt k s) : Γ ⊢[PRAAx] Sparse.bounded degrees (data m P X s k) K N := by
  unfold Sparse.bounded
  ipra_enter [hi] with [b,hk] using [subst_bounded,subst_inst2,subst_data]
  ipra_rw [degrees_at]
  exact bounded_at b hi hk

theorem value_slice (hN : Γ ⊢[PRAAx] le one N) (b : Γ ⊢[PRAAx] bounded P s K N)
    (a : Γ ⊢[PRAAx] outside X Y s k) (c : Γ ⊢[PRAAx] later m Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq (value m P Y s K) (point m N (slice m P X s K N k) (entry Y k) N) m m := by
  refine matEq_trans ?_ (matEq_symm (Sparse.point_collect terms _ _ hN (slice_bound _ _ b hk)))
  apply sum_agrees
  unfold agrees
  ipra_enter [hi] with [a,c,hk] using [subst_matEq,subst_inst2,subst_data,subst_entry,
    subst_outside,subst_later]
  ipra_rw [Sparse.terms_at,terms_at,terms_at,degrees_at] using [subst_matEq,subst_matMul,subst_power]
  exact isolate _ _ a c hk

#print axioms terms_at
#print axioms degrees_at
#print axioms bounded_at
#print axioms value_slice

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
