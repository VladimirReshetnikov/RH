import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScan

/-! # Computing a list of distinct prime kernels

Use the same retained address for the modulus and multiplier.
The partner is computed separately from those two entries. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels

def keptCount (b : ClassTable) (f : PTm 2) (N : PTm 1) :=
  FirstCover.length (b.scan f) N (var 0)

def retained (b : ClassTable) (f : PTm 2) (N : PTm 1) : ClassTable :=
  let a := FirstCover.entry (b.scan f) (inst1 N (var 1)) (var 1) (var 0)
  let read (r : PTm 2) := inst2 r a (var 1)
  { b with T := read b.T, m := read b.m, S := read b.S }

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f : PTm 2} {N i j : PTm 1}

theorem retained_at (b : ClassTable) (f : PTm 2) (N t : PTm 1) :
    let i := FirstCover.entry (b.scan f) N (var 0) t
    (b.retained f N).modulus t = b.modulus i ∧ (b.retained f N).left t = b.left i := by
  have read (r : PTm 2) :
      Syn.subst ![t,var 0] (inst2 r
        (FirstCover.entry (b.scan f) (inst1 N (var 1)) (var 1) (var 0)) (var 1)) =
      inst2 r (FirstCover.entry (b.scan f) N (var 0) t) (var 0) := by
    simp only [subst_inst2,FirstCover.subst_entry,subst_inst1,
      Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  exact ⟨read b.m,read b.T⟩

theorem Candidates.kept (h : b.Candidates M x f N) (hi : lt i (b.keptCount f N) ∈ theory M x) :
    let a := FirstCover.entry (b.scan f) N (var 0) i
    lt a N ∈ theory M x ∧ active M x f a := by
  obtain ⟨ha,hit,_⟩ := FirstCover.entry_spec hi
  exact ⟨ha,((h.matches_iff ha ha).mp hit).1⟩

theorem Candidates.primeList (h : b.Candidates M x f N) :
    (b.retained f N).PrimeList M x (b.keptCount f N) := by
  constructor
  · intro t ht
    obtain ⟨ha,ok⟩ := h.kept ht
    rw [(retained_at b f N t).1]
    exact h.modulus _ ha ok
  · intro t ht
    obtain ⟨ha,ok⟩ := h.kept ht
    rw [(retained_at b f N t).1]
    exact h.bound _ ha ok
  · intro t ht
    obtain ⟨ha,ok⟩ := h.kept ht
    rw [(retained_at b f N t).1,(retained_at b f N t).2]
    exact h.kernel _ ha ok
  · intro t s ht hs eq inc
    obtain ⟨ht',at'⟩ := h.kept ht
    obtain ⟨hs',as'⟩ := h.kept (ipra_fact [hs,ht] => lt_of_lt_of_le hs (le_of_lt ht))
    rw [(retained_at b f N t).1,(retained_at b f N s).1] at eq
    rw [(retained_at b f N t).1,(retained_at b f N t).2,(retained_at b f N s).2] at inc
    exact FirstCover.separated hs ht ((h.matches_iff hs' ht').mpr ⟨as',at',eq,inc⟩)

#print axioms retained_at
#print axioms Candidates.kept
#print axioms Candidates.primeList

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
