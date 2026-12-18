import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupCost

/-! # Translating a whole family before choosing the common roots

The valuation budget is computed on the original rows at I+X.
It is preserved as an extended rational value, even when an
original evaluation is zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open RationalCyclotomicLattice (action subst_action)
open RationalMatrixHorner.Multivariate.Translation (shifted subst_shifted width subst_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K k r L : PTm n}

private def body : PTm 2 :=
  let x := fstT (var (n := 2) 1)
  let y := sndT (var (n := 2) 1)
  let D := sndT x
  let Q := shifted (fstT x) (polynomial D (var 0)) (fstT y) (fstT (sndT y)) (sndT (sndT y))
  pairT Q (pairT (original D (var 0)) zero)

def groupRows (m D s d N K : PTm n) :=
  sequence body K (pairT (pairT m D) (pairT s (pairT d N)))
ipra_subst groupRows [subst_sequence]

theorem groupRows_at (m D s d N : PTm n) (hk : Γ ⊢[PRAAx] lt k K) :
    let F := groupRows m D s d N K
    Γ ⊢[PRAAx] polynomial F k ≐ shifted m (polynomial D k) s d N ⋏ original F k ≐ original D k := by
  have q : Γ ⊢[PRAAx] entry (groupRows m D s d N K) k ≐
      pairT (shifted m (polynomial D k) s d N) (pairT (original D k) zero) := by
    refine (sequence_decode _ hk).eqTrans ?_
    ipra_eval [body,subst_shifted,subst_polynomial,subst_original]
  dsimp only [polynomial,original]
  ipra_rw [q,snd_pair]
  exact .andI (fst_pair _ _) (fst_pair _ _)

theorem groupRows_valid (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L) :
    Γ ⊢[PRAAx] rows p U m H (groupRows m D s d N K) s (width d N s) N K r L := by
  unfold rows
  ipra_enter [hk] with [hp,hN,a] using [subst_prime,subst_rows,subst_valid,subst_groupRows,
    subst_width,subst_polynomial,subst_original]
  ipra_scope k sh _
  have e := groupRows_at (sh m) (sh D) (sh s) (sh d) (sh N) hk
  ipra_rw [e.andE₁,e.andE₂] using [subst_valid]
  exact valid_shifted hp hN (rows_at a hk)

def sourceCosts : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let D := fstT (fstT b)
  sourceCost (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (polynomial D (var 0)) (original D (var 0)) (sndT (fstT b)) (fstT (sndT b))

def sourceSum (p U m H D s d K : PTm n) := valSum sourceCosts K (source p U m H D s d)
ipra_subst sourceSum [subst_valSum,subst_source]

theorem sourceCosts_at (p U m H D s d k : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceCosts k (source p U m H D s d) ≐
      sourceCost p U m H (polynomial D k) (original D k) s d := by
  ipra_eval [sourceCosts,source,args,subst_sourceCost,subst_polynomial,subst_original]

theorem source_le (p U m H D s d : PTm n) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (sourceCost p U m H (polynomial D k) (original D k) s d)
      (sourceSum p U m H D s d K) :=
  valLE_trans (valEq_of_eq (sourceCosts_at _ _ _ _ _ _ _ _)).andE₂ (valSum_le_of_mem _ _ hk)

private theorem compare_source (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valEq
      (inst2 costs k (source p U m H (groupRows m D s d N K) s (width d N s)))
      (inst2 sourceCosts k (source p U m H D s d)) := by
  have e := groupRows_at m D s d N hk
  have b := rows_at a hk
  refine valEq_trans (valEq_of_eq (old_cost _ _ _ _ _ _ _ _ _ _))
    (valEq_trans ?_ (valEq_of_eq (sourceCosts_at _ _ _ _ _ _ _ _).eqSymm))
  ipra_rw [e.andE₁,e.andE₂] using [subst_valEq,subst_cost]
  exact shifted_cost hp u hN b.andE₁ b.andE₂.andE₁ (integral_initial b.andE₂.andE₂)

theorem groupRows_sum (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L) :
    Γ ⊢[PRAAx] valEq (initialSum p U m H (groupRows m D s d N K) s (width d N s) K)
      (sourceSum p U m H D s d K) := by
  refine valSum_congr _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,u,hN,a] using [subst_prime,subst_action,subst_rows,subst_valEq,
    subst_inst2,subst_source,subst_groupRows,subst_width]
  exact compare_source hp u hN a hk

#print axioms groupRows_at
#print axioms groupRows_valid
#print axioms sourceCosts_at
#print axioms source_le
#print axioms groupRows_sum

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
